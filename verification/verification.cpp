// Finite checks for James Foote's RNA inverse-folding manuscript.
// Build: c++ -O3 -std=c++17 verification.cpp -o verify
// Run:   ./verify
//
// Requires about 780 MB for the largest interval table. All inputs are
// constructed in this file. The first check enumerates designs of the
// 93-site clause; the other two independently check the six 13,938-site
// representatives. The manuscript gives the arbitrary-length transfer argument
// and global reduction. End-to-end formal verification remains open.

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <exception>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace clause_enumeration {

using Word = std::string;  // entries 0,1,2,3 represent A,C,U,G
const std::string branch = "(((.((((((.).).).)(..)(.)).))))";
constexpr int limit = 93;
constexpr int unit = limit + 1;

struct Target {
    std::string text;
    std::vector<int> mate;
    int score = 0;

    explicit Target(const std::string& s) : text(s), mate(s.size(), -1) {
        if (s.size() > limit) throw std::logic_error("Target too long");
        std::vector<int> stack;
        for (int i = 0; i < static_cast<int>(s.size()); ++i) {
            if (s[i] == '(') stack.push_back(i);
            else if (s[i] == ')') {
                if (stack.empty()) throw std::logic_error("Unbalanced target");
                int k = stack.back();
                stack.pop_back();
                mate[i] = k;
                mate[k] = i;
                ++score;
            } else if (s[i] != '.') throw std::logic_error("Invalid character");
        }
        if (!stack.empty()) throw std::logic_error("Unbalanced target");
    }

    bool uniquely_realized(const Word& word) const {
        int n = static_cast<int>(text.size());
        if (static_cast<int>(word.size()) != n) throw std::logic_error("Wrong word length");
        for (int i = 0; i < n; ++i)
            if (mate[i] >= 0 && (word[i] ^ word[mate[i]]) != 2) return false;
        // Enclose the endpoints or split the interval at any interior cut.
        // Each pair earns unit, and each off-target pair earns one additional point.
        std::int16_t table[limit + 1][limit + 1] = {};
        for (int size = 2; size <= n; ++size) {
            for (int i = 0, j = size; j <= n; ++i, ++j) {
                int best = 0;
                if ((word[i] ^ word[j-1]) == 2)
                    best = table[i+1][j-1] + unit + (mate[i] != j-1);
                for (int k = i + 1; k < j; ++k)
                    best = std::max(best, table[i][k] + table[k][j]);
                table[i][j] = static_cast<std::int16_t>(best);
            }
        }
        return table[0][n] == score * unit;
    }
};

struct Face {
    std::vector<int> dots;
    std::vector<std::pair<int,int>> neighbors;  // neighbor and opening site
};

std::vector<std::vector<int>> insertion_order(const Target& target) {
    std::vector<Face> faces(1);
    std::vector<int> stack{0};
    for (int i = 0; i < static_cast<int>(target.text.size()); ++i) {
        if (target.text[i] == '(') {
            int parent = stack.back(), child = static_cast<int>(faces.size());
            faces.emplace_back();
            faces[parent].neighbors.emplace_back(child, i);
            faces[child].neighbors.emplace_back(parent, i);
            stack.push_back(child);
        } else if (target.text[i] == ')') stack.pop_back();
        else faces[stack.back()].dots.push_back(i);
    }
    // Starting at the highest-degree face reduces the number of words tested.
    int root = 0;
    for (int i = 1; i < static_cast<int>(faces.size()); ++i)
        if (faces[i].neighbors.size() > faces[root].neighbors.size()) root = i;
    std::vector<std::vector<int>> order;
    std::vector<bool> visited(faces.size(), false);
    std::queue<int> pending;
    pending.push(root);
    visited[root] = true;
    for (int dot : faces[root].dots) order.push_back({dot});
    while (!pending.empty()) {
        int face = pending.front();
        pending.pop();
        for (auto [neighbor, left] : faces[face].neighbors) {
            if (visited[neighbor]) continue;
            visited[neighbor] = true;
            pending.push(neighbor);
            order.push_back({left, target.mate[left]});
            for (int dot : faces[neighbor].dots) order.push_back({dot});
        }
    }
    return order;
}

std::vector<Word> branch_designs() {
    Target target(branch);
    std::vector<int> sites;
    std::vector<Word> words{Word()};
    for (const auto& added : insertion_order(target)) {
        if (added.size() == 2) {
            int between = static_cast<int>(std::count_if(sites.begin(), sites.end(),
                [&](int k) { return added[0] < k && k < added[1]; }));
            if (target.mate[added[0]] != added[1] ||
                (between != 0 && between != static_cast<int>(sites.size())))
                throw std::logic_error("Inserted pair does not occupy a cyclic gap");
        } else if (target.text[added[0]] != '.') throw std::logic_error("Expected dot");
        auto next_sites = sites;
        next_sites.insert(next_sites.end(), added.begin(), added.end());
        std::sort(next_sites.begin(), next_sites.end());
        if (std::adjacent_find(next_sites.begin(), next_sites.end()) != next_sites.end())
            throw std::logic_error("Site inserted twice");
        std::string shape;
        for (int pos : next_sites) shape += target.text[pos];
        Target next_target(shape);
        std::vector<Word> survivors;
        for (const auto& old_word : words) {
            for (int base = 0; base < 4; ++base) {
                Word w;
                std::size_t old = 0;
                for (int pos : next_sites) {
                    if (pos == added.front()) w.push_back(static_cast<char>(base));
                    else if (pos == added.back()) w.push_back(static_cast<char>(base ^ 2));
                    else w.push_back(old_word.at(old++));
                }
                if (next_target.uniquely_realized(w)) survivors.push_back(w);
            }
        }
        words.swap(survivors);
        sites.swap(next_sites);
    }
    if (sites.size() != branch.size()) throw std::logic_error("Incomplete coverage");
    return words;
}

void run() {
    auto words = branch_designs();
    auto n = words.size();
    Target pair(branch + branch), full(branch + branch + branch);
    std::vector<std::vector<bool>> allowed(n, std::vector<bool>(n));
    for (std::size_t a = 0; a < n; ++a)
        for (std::size_t b = 0; b < n; ++b)
            allowed[a][b] = pair.uniquely_realized(words[a] + words[b]);
    int checked = 0, designs = 0;
    std::array<int, 8> sign_masks{};
    std::array<int, 4> common_heads{};
    for (std::size_t a = 0; a < n; ++a)
        for (std::size_t b = 0; b < n; ++b)
            for (std::size_t c = 0; c < n; ++c) {
                // Any rival on two cyclically consecutive branches lifts by
                // retaining all eleven target pairs of the remaining branch.
                if (!(allowed[a][b] && allowed[b][c] && allowed[c][a])) continue;
                ++checked;
                if (!full.uniquely_realized(words[a] + words[b] + words[c])) continue;
                ++designs;
                int mask = 0, head = words[a][6];
                for (auto index : {a, b, c}) {
                    const auto& w = words[index];
                    int dot = w[10];
                    if (w[6] != head || ((dot ^ head) & 1) == 0)
                        throw std::logic_error("Counterexample to common head or dot class");
                    for (int i = 6; i <= 9; ++i)
                        if (w[i] != head) throw std::logic_error("Varying opening");
                    for (int i = 10; i <= 16; i += 2)
                        if (w[i] != dot) throw std::logic_error("Varying signal dot");
                    mask = 2 * mask + ((dot - head + 4) % 4 == 1);
                }
                ++sign_masks[mask];
                ++common_heads[head];
            }
    std::cout << "standalone branch designs " << n << "\nbranch triples " << n*n*n
              << "\ntriples passing pair projections " << checked
              << "\nfull designs " << designs << "\nsign mask counts";
    for (int count : sign_masks) std::cout << ' ' << count;
    std::cout << "\ncommon head counts";
    for (int count : common_heads) std::cout << ' ' << count;
    std::cout << '\n';
    if (n != 72 || checked != 1968 || designs != 96 ||
        sign_masks != std::array<int,8>{0,16,16,16,16,16,16,0} ||
        common_heads != std::array<int,4>{24,24,24,24})
        throw std::logic_error("Unexpected clause enumeration counts");
}

}  // namespace clause_enumeration

namespace rotated_contour {

int base_index(char symbol) {
    switch (symbol) {
        case 'A': return 0;
        case 'C': return 1;
        case 'U': return 2;
        case 'G': return 3;
        default: throw std::logic_error("Invalid base");
    }
}

void check(const std::array<int, 3>& lengths) {
    const std::array<std::string,3> prefix{"AACACC", "CCCACC", "UGGAGG"};
    const std::array<std::string,3> suffix{"CUUGUGAGAGGUU", "CUUGUGAGAGGGG", "GUUCUCACACCCA"};
    std::string word, shape;
    for (int arm = 0; arm < 3; ++arm) {
        int h = lengths[arm];
        char dot = "CCG"[arm];
        word += prefix[arm];
        shape += "(((.((";
        word.append(h, 'A');
        shape.append(h, '(');
        word.append(128, dot);
        shape.append(128, '.');
        for (int i = 0; i < h; ++i) {
            word += 'U';
            shape += ')';
            if (i + 1 < h) {
                word += dot;
                shape += '.';
            }
        }
        word += suffix[arm];
        shape += "(..)(.)).))))";
    }
    const int n = static_cast<int>(word.size());
    const int cut = lengths[0] / 2 + 11;
    if (n != 13938 || word.size() != shape.size()) throw std::logic_error("Length");
    std::vector<int> mate(n, -1), stack;
    int pairs = 0;
    for (int pos = 0; pos < n; ++pos) {
        if (shape[pos] == '(') stack.push_back(pos);
        if (shape[pos] != ')') continue;
        if (stack.empty()) throw std::logic_error("Unbalanced target");
        int opening = stack.back();
        stack.pop_back();
        if ((base_index(word[opening]) ^ base_index(word[pos])) != 2)
            throw std::logic_error("Incompatible pair");
        int a = (opening + n - cut) % n, b = (pos + n - cut) % n;
        mate[a] = b;
        mate[b] = a;
        ++pairs;
    }
    if (!stack.empty() || pairs != 4521) throw std::logic_error("Target pair count");
    std::rotate(word.begin(), word.begin() + cut, word.end());

    // The half-open interval [start,end) is stored in row end, column start.
    const int radix = 1 + n / 2;
    const std::size_t pitch = n + 1;
    std::vector<std::int32_t> table(pitch * pitch);
    std::array<std::vector<int>, 4> positions;
    for (int right = 0; right < n; ++right) {
        auto* row = table.data() + (right + 1) * pitch;
        const auto* prior = row - pitch;
        std::copy(prior, prior + right + 1, row);
        int symbol = base_index(word[right]);
        for (int left : positions[symbol ^ 2]) {
            const auto* prefix_row = table.data() + left * pitch;
            int enclosed = prior[left + 1];
            int paired = radix + (mate[right] != left);
            for (int start = 0; start <= left; ++start)
                row[start] = std::max(row[start], prefix_row[start] + enclosed + paired);
        }
        positions[symbol].push_back(right);
    }
    int result = table[n * pitch];
    std::cout << lengths[0] << ',' << lengths[1] << ',' << lengths[2]
              << " cut " << cut << " score " << result / radix
              << " max off-target pairs " << result % radix << std::endl;
    if (result != pairs * radix) throw std::logic_error("Competing fold");
}

void run() {
    std::array<int,3> lengths{900,1500,2100};
    do {
        check(lengths);
    } while (std::next_permutation(lengths.begin(), lengths.end()));
}

}  // namespace rotated_contour

namespace witness_uniqueness {

struct Frame {
    int x;
    int sign;
    int outer;
    int inner;
};

struct Word {
    std::string bases;
    std::string target;

    void append(char base, char token, int count = 1) {
        bases.append(count, base);
        target.append(count, token);
    }
};

char letter(int index) {
    return "ACUG"[(index + 16) % 4];
}

char complement(char base) {
    switch (base) {
        case 'A': return 'U';
        case 'U': return 'A';
        case 'C': return 'G';
        case 'G': return 'C';
    }
    throw std::invalid_argument("Unknown letter");
}

Word make_word(const std::array<int, 3>& lengths, int tip) {
    const std::array<Frame, 3> frames{{
        {3, 1, 0, 0}, {3, 1, 1, 1}, {1, -1, 2, 3}
    }};
    Word result;
    for (int i = 0; i < 3; ++i) {
        const Frame frame = frames[i];
        const auto z = [&](int j) { return letter(frame.x + j * frame.sign); };
        result.append(letter(frame.outer), '(');
        result.append(letter(frame.inner), '(');
        result.append(z(2), '(');
        result.append(z(1), '.');
        result.append(z(2), '(', 2);
        result.append(z(1), '(', lengths[i]);
        result.append(z(2), '.', tip);
        for (int j = 1; j < lengths[i]; ++j) {
            result.append(z(3), ')');
            result.append(z(2), '.');
        }
        result.append(z(3), ')');
        for (int j : {2, 3}) {
            result.append(z(j), '(');
            result.append(z(j + 1), '.', j == 2 ? 2 : 1);
            result.append(z(j + 2), ')');
        }
        result.append(z(0), ')');
        result.append(z(1), '.');
        result.append(z(0), ')', 2);
        result.append(letter(frame.inner + 2), ')');
        result.append(letter(frame.outer + 2), ')');
    }
    return result;
}

// Each cell stores twice the optimal score plus an ambiguity bit. A tied
// new first-site choice gives a second distinct optimum even when the
// individual choices each have a unique maximizing matching.
std::pair<int, bool> optimum_and_ambiguity(const Word& word) {
    using Cell = std::int16_t;
    const int n = static_cast<int>(word.bases.size());
    if (n >= 32767) throw std::invalid_argument("Word exceeds 16-bit score bound");
    const int stride = (n + 32) & ~31;
    std::vector<Cell> cells(static_cast<std::size_t>(n + 1) * stride);
    for (int i = n - 1; i >= 0; --i) {
        Cell* row = cells.data() + static_cast<std::size_t>(i) * stride;
        const Cell* next = row + stride;
        std::copy(next + i + 1, next + n + 1, row + i + 1);
        for (int partner = i + 1; partner < n; ++partner) {
            if (word.bases[partner] != complement(word.bases[i])) continue;
            const Cell* suffix = cells.data() + static_cast<std::size_t>(partner + 1) * stride;
            const Cell added = static_cast<Cell>((next[partner] & ~1) + 2);
            const bool ambiguous_left = (next[partner] & 1) != 0;
            if (ambiguous_left) {
                for (int j = partner + 1; j <= n; ++j) {
                    const Cell alternative = static_cast<Cell>((suffix[j] | 1) + added);
                    row[j] = static_cast<Cell>(std::max(row[j], alternative) | (row[j] == alternative));
                }
            } else {
                for (int j = partner + 1; j <= n; ++j) {
                    const Cell alternative = static_cast<Cell>(suffix[j] + added);
                    row[j] = static_cast<Cell>(std::max(row[j], alternative) | (row[j] == alternative));
                }
            }
        }
    }
    return {cells[n] / 2, static_cast<bool>(cells[n] & 1)};
}

// For the projection that deletes target dots, a new target edge is
// determined unambiguously by an outward letter unused at its loop.
// Distinct outgoing letters around every loop therefore ensure that
// the target is the only matching saturating this projection.
bool compatible_and_distinct_outgoing(const Word& word) {
    std::vector<std::pair<int, unsigned>> stack{{-1, 0}};
    auto add = [&](char base) {
        unsigned bit = 1u << std::string("ACUG").find(base);
        if (stack.back().second & bit) return false;
        stack.back().second |= bit;
        return true;
    };
    for (std::size_t i = 0; i < word.bases.size(); ++i) {
        char base = word.bases[i];
        switch (word.target[i]) {
            case '(':
                if (!add(base)) return false;
                stack.emplace_back(static_cast<int>(i), 0);
                break;
            case ')':
                if (stack.size() == 1 || !add(base)) return false;
                if (word.bases[stack.back().first] != complement(base)) return false;
                stack.pop_back();
                break;
            case '.': break;
            default: return false;
        }
    }
    return stack.size() == 1;
}

bool check_witness(const std::array<int, 3>& lengths, int tip, std::size_t expected_length,
                   int expected_score) {
    const Word word = make_word(lengths, tip);
    if (word.bases.size() != expected_length || word.target.size() != expected_length ||
        !compatible_and_distinct_outgoing(word)) return false;
    const auto optimum = optimum_and_ambiguity(word);
    const int target = static_cast<int>(std::count(word.target.begin(), word.target.end(), '('));
    std::cout << lengths[0] << ' ' << lengths[1] << ' ' << lengths[2]
              << "  tip " << tip << "  length " << word.bases.size() << "  target " << target
              << "  optimum " << optimum.first << "  ambiguous " << optimum.second << std::endl;
    return target == expected_score && optimum.first == expected_score && !optimum.second;
}

void run() {
    if (!check_witness({4, 4, 4}, 1, 93, 33))
        throw std::logic_error("Unexpected result for the 93-site witness");
    std::array<int, 3> lengths{{900, 1500, 2100}};
    do {
        if (!check_witness(lengths, 128, 13938, 4521))
            throw std::logic_error("Unexpected result for a long representative");
    } while (std::next_permutation(lengths.begin(), lengths.end()));
}

}  // namespace witness_uniqueness

int main() {
    try {
        std::cout << "Clause enumeration" << std::endl;
        clause_enumeration::run();
        std::cout << "Rotated-contour scores" << std::endl;
        rotated_contour::run();
        std::cout << "Witness scores and uniqueness" << std::endl;
        witness_uniqueness::run();
        std::cout << "All three checks passed." << std::endl;
        return 0;
    } catch (const std::exception& error) {
        std::cerr << "Verification failed: " << error.what() << '\n';
        return 1;
    }
}
