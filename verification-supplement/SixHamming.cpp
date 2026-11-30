// Exact Watson–Crick interval DP. The objective is B times the number of pairs
// plus the Hamming distance between the token trace and the proposed target.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <regex>
#include <stdexcept>
#include <string>
#include <vector>

struct Site { char base, token; };
using Word = std::vector<Site>;
using Score = std::int32_t;

static char partner(char b) {
    switch (b) { case 'A': return 'U'; case 'U': return 'A';
                 case 'C': return 'G'; case 'G': return 'C'; }
    throw std::runtime_error("non-Watson-Crick letter");
}

static Word readWitness(const char* path) {
    std::ifstream input(path);
    std::string line;
    while (std::getline(input, line)) {
        if (line.rfind("def sites : Array Site := #[", 0) != 0) continue;
        std::regex site(R"(\(\.([ACGU]),\.(op|cl|dot)\))");
        Word w;
        for (std::sregex_iterator it(line.begin(), line.end(), site), end; it != end; ++it) {
            std::string token = (*it)[2].str();
            w.push_back({(*it)[1].str()[0], token == "op" ? '(' : token == "cl" ? ')' : '.'});
        }
        if (w.size() == 93) return w;
        throw std::runtime_error("wrong number of annotated sites");
    }
    throw std::runtime_error("missing witness declaration");
}

static Word arm(char dot, int height, int tip) {
    Word a(height, {'A', '('});
    a.insert(a.end(), tip, {dot, '.'});
    for (int j = 0; j < height; ++j) {
        a.push_back({'U', ')'});
        if (j+1 < height) a.push_back({dot, '.'});
    }
    return a;
}

static Word expand(const Word& seed, const std::array<int,3>& heights, int tip) {
    Word word;
    for (int b = 0; b < 3; ++b) {
        auto begin = seed.begin() + 31*b;
        auto first = begin + 6;
        char dot = first[4].base;
        Word original = arm(dot, 4, 1);
        if (dot != "CCG"[b] || !std::equal(original.begin(), original.end(), first,
                [](Site a, Site b) { return a.base == b.base && a.token == b.token; }))
            throw std::runtime_error("unexpected seed arm");
        Word replacement = arm(dot, heights[b], tip);
        word.insert(word.end(), begin, first);
        word.insert(word.end(), replacement.begin(), replacement.end());
        word.insert(word.end(), first+original.size(), begin+31);
    }
    return word;
}

static int validateTarget(const Word& w) {
    std::vector<char> pending;
    int pairs = 0;
    for (Site s : w) {
        if (s.token == '(') pending.push_back(s.base);
        else if (s.token == ')') {
            if (pending.empty() || partner(pending.back()) != s.base)
                throw std::runtime_error("incompatible target");
            pending.pop_back();
            ++pairs;
        } else if (s.token != '.') throw std::runtime_error("bad token");
    }
    if (!pending.empty()) throw std::runtime_error("unclosed pair");
    return pairs;
}

// Store exact affine pieces on the four residue classes of the right endpoint.
// The separate SixCertificate checker reads these tables as untrusted bounds.
static void exportTable(const std::vector<std::vector<Score>>& d, std::ostream& out) {
    const int n = static_cast<int>(d.size())-1, stride = 4;
    out << n << ' ' << stride << '\n';
    for (int i = n; i >= 0; --i) {
        for (int residue = 0; residue < stride; ++residue) {
            const int first = i+(residue+stride-i%stride)%stride;
            std::vector<std::pair<Score,int>> pieces;
            for (int j = first+stride; j <= n; j += stride) {
                Score slope = d[i][j-i]-d[i][j-i-stride];
                if (pieces.empty() || pieces.back().first != slope) pieces.emplace_back(slope,1);
                else ++pieces.back().second;
            }
            out << (first <= n ? d[i][first-i] : 0) << ' ' << pieces.size();
            for (const auto& [slope,steps] : pieces) out << ' ' << slope << ' ' << steps;
            out << '\n';
        }
    }
    if (!out) throw std::runtime_error("failed to write upper-bound table");
}

// D[i,j) subtracts the Hamming score of the all-dot trace on [i,j).
// Leaving i free has incremental score zero. Pairing i,k changes their
// dot tokens to '(' and ')' and retains both disjoint subinterval scores.
static Score optimized(const Word& w, std::ostream* exportTo = nullptr) {
    const int n = static_cast<int>(w.size());
    const int B = n+1;
    if (std::int64_t(n/2)*B+n > std::numeric_limits<Score>::max())
        throw std::runtime_error("score does not fit int32");
    std::vector<std::vector<Score>> d(n+1);
    d[n] = {0};
    int allDots = 0;
    for (int i = n-1; i >= 0; --i) {
        allDots += w[i].token != '.';
        const auto& after = d[i+1];
        d[i].resize(n+1-i);
        std::copy(after.begin(), after.end(), d[i].begin()+1);
        Score record = -1;
        for (int k = i+1; k < n; ++k) {
            if (w[k].base != partner(w[i].base)) continue;
            const Score gain = after[k-i-1] + B
                + (w[i].token != '(') - (w[i].token != '.')
                + (w[k].token != ')') - (w[k].token != '.');
            // A prior partner with at least this gain dominates this k:
            // its suffix includes [k+1,j), and extra sites may be skipped free.
            if (gain <= record) continue;
            record = gain;
            Score* dest = d[i].data()+(k+1-i);
            const auto& suffix = d[k+1];
            for (std::size_t j = 0; j < suffix.size(); ++j)
                dest[j] = std::max(dest[j], gain + suffix[j]);
        }
    }
    if (exportTo) exportTable(d,*exportTo);
    return d[0][n] + allDots;
}

// Independent unnormalized interval recurrence using the rightmost site.
static Score direct(const Word& w) {
    int n = static_cast<int>(w.size()), B = n+1;
    std::vector<std::vector<Score>> d(n+1, std::vector<Score>(n+1));
    for (int j = 1; j <= n; ++j) {
        int last = j-1;
        for (int i = last; i >= 0; --i) {
            Score best = d[i][last] + (w[last].token != '.');
            for (int k = i; k < last; ++k) {
                if (w[k].base != partner(w[last].base)) continue;
                best = std::max(best, d[i][k] + d[k+1][last] + B
                    + (w[k].token != '(') + (w[last].token != ')'));
            }
            d[i][j] = best;
        }
    }
    return d[0][n];
}

static std::size_t smallComparisons() {
    std::size_t tests = 0;
    for (int n = 0, cases = 1; n <= 4; ++n, cases *= 12) {
        for (int bits = 0; bits < cases; ++bits) {
            int value = bits;
            Word w;
            for (int i = 0; i < n; ++i, value /= 12) {
                int choice = value % 12;
                w.push_back({"ACGU"[choice/3], ".()"[choice%3]});
            }
            if (direct(w) != optimized(w)) throw std::runtime_error("self-test mismatch");
            ++tests;
        }
    }
    return tests;
}

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) { std::cerr << "usage: SixHamming Witness93.lean [certificate-directory]\n"; return 2; }
    Word seed = readWitness(argv[1]);
    if (validateTarget(seed) != 33 || direct(seed) != 33*94 || optimized(seed) != 33*94)
        throw std::runtime_error("seed score mismatch");
    std::cout << "independent small comparisons " << smallComparisons()
              << "; seed 93,33,3102" << std::endl;
    std::array<int,3> heights{900,1500,2100};
    do {
        Word w = expand(seed, heights, 128);
        int pairs = validateTarget(w);
        if (w.size() != 13938 || pairs != 4521) throw std::runtime_error("target mismatch");
        std::ofstream out;
        if (argc == 3) {
            const std::string file = std::string(argv[2]) + "/" + std::to_string(heights[0]) + "-"
                + std::to_string(heights[1]) + "-" + std::to_string(heights[2]) + ".hcert";
            out.open(file);
            if (!out) throw std::runtime_error("cannot open certificate destination");
        }
        Score best = optimized(w, argc == 3 ? &out : nullptr);
        int B = static_cast<int>(w.size()) + 1;
        std::cout << heights[0] << ',' << heights[1] << ',' << heights[2]
                  << " score " << best << " pairs " << best/B
                  << " mismatch " << best%B << std::endl;
        if (best != pairs*B) throw std::runtime_error("competitive alternative");
    } while (std::next_permutation(heights.begin(), heights.end()));
}
