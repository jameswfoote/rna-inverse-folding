// Upper-bound certificate checker. Input is a table of piecewise-affine scores
// on endpoint residue classes. This program never maximizes a folding score.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Score = std::int32_t;
struct Row {
    std::vector<Score> values;    // half-open intervals [row,j)
    std::vector<int> corners;     // absolute right endpoints of affine pieces
};
struct Word { std::string bases, target; };

static void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

static int integer() {
    int result;
    require(static_cast<bool>(std::cin >> result), "invalid or incomplete certificate");
    return result;
}

static char complement(char base) {
    switch (base) {
        case 'A': return 'U'; case 'C': return 'G'; case 'U': return 'A'; case 'G': return 'C';
    }
    throw std::runtime_error("unexpected nucleotide");
}

// Letter frames printed in the manuscript, independently of the DP producer.
static Word assemble(const std::array<int,3>& h) {
    std::array<std::string,3> left{"AACACC","CCCACC","UGGAGG"};
    std::array<std::string,3> right{"CUUGUGAGAGGUU","CUUGUGAGAGGGG","GUUCUCACACCCA"};
    Word w;
    for (int i = 0; i < 3; ++i) {
        char d = "CCG"[i];
        w.bases += left[i];
        w.target += "(((.((";
        w.bases.append(h[i], 'A'); w.target.append(h[i], '(');
        w.bases.append(128, d); w.target.append(128, '.');
        for (int j = 0; j < h[i]; ++j) {
            w.bases += 'U'; w.target += ')';
            if (j+1 < h[i]) { w.bases += d; w.target += '.'; }
        }
        w.bases += right[i]; w.target += "(..)(.)).))))";
    }
    return w;
}

static int targetPairs(const Word& w) {
    int count = 0;
    std::vector<char> stack;
    require(w.bases.size() == w.target.size(), "annotation length");
    for (size_t i = 0; i < w.bases.size(); ++i) {
        if (w.target[i] == '(') stack.push_back(w.bases[i]);
        else if (w.target[i] == ')') {
            require(!stack.empty() && stack.back() == complement(w.bases[i]), "incompatible target");
            stack.pop_back();
            ++count;
        } else require(w.target[i] == '.', "bad target token");
    }
    require(stack.empty(), "unbalanced target");
    return count;
}

static std::uint64_t decode(Row& row, int i, int n, int stride, int limit) {
    row.values.resize(n-i+1);
    std::uint64_t runs = 0;
    for (int r = 0; r < stride; ++r) {
        int j = i + (r+stride-i%stride)%stride;
        std::int64_t value = integer();
        int count = integer();
        require(count >= 0 && count <= n, "invalid run count");
        runs += count;
        if (j > n) { require(value == 0 && count == 0, "nonempty absent residue"); continue; }
        require(0 <= value && value <= limit, "initial value out of range");
        row.values[j-i] = static_cast<Score>(value);
        row.corners.push_back(j);
        for (int t = 0; t < count; ++t) {
            int step = integer(), length = integer();
            require(0 < length && length <= (n-j)/stride, "invalid affine run length");
            for (int s = 0; s < length; ++s) {
                j += stride;
                value += step;
                require(0 <= value && value <= limit, "decoded score out of range");
                row.values[j-i] = static_cast<Score>(value);
            }
            row.corners.push_back(j);
        }
        require(n-j < stride, "incomplete endpoint coverage");
    }
    std::sort(row.corners.begin(), row.corners.end());
    require(row.values[0] == 0, "nonzero normalized empty interval");
    return runs;
}

struct Counts {
    std::uint64_t splits = 0, retained = 0, comparisons = 0, runs = 0;
};

// Check P(j) >= offset+Q(j) throughout the child row. On each endpoint
// residue class P-Q is affine between consecutive corners of either row.
// Its minimum on each such interval is attained at one of the endpoints.
static void dominates(const Row& p, int i, const Row& q, int k, Score offset, Counts& counts) {
    auto parentBegin = std::lower_bound(p.corners.begin(),p.corners.end(),k);
    counts.comparisons += (p.corners.end()-parentBegin) + q.corners.size();
    const Score* pv = p.values.data()+(k-i);
    const Score* qv = q.values.data();
    for (auto it = parentBegin; it != p.corners.end(); ++it) {
        int t = *it-k;
        require(pv[t]-qv[t] >= offset, "violated upper bound at parent corner");
    }
    for (int j : q.corners) {
        int t = j-k;
        require(pv[t]-qv[t] >= offset, "violated upper bound at child corner");
    }
}

int main(int argc, char** argv) {
    try {
        require(argc == 4, "usage: SixCertificate height0 height1 height2 < table");
        std::array<int,3> h{std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3])};
        auto sorted = h; std::sort(sorted.begin(),sorted.end());
        require(sorted == std::array<int,3>{900,1500,2100}, "unknown representative");
        Word w = assemble(h);
        int pairs = targetPairs(w), n = integer(), stride = integer();
        require(n == 13938 && n == static_cast<int>(w.bases.size()) && stride == 4 && pairs == 4521,
                "representative dimensions");
        int B = n+1, limit = n/2*B + n;
        Counts counts;
        std::vector<Row> table(n+1);
        int allDots = 0;
        for (int i = n; i >= 0; --i) {
            counts.runs += decode(table[i],i,n,stride,limit);
            if (i == n) continue;
            allDots += w.target[i] != '.';
            dominates(table[i],i,table[i+1],i+1,0,counts);
            int record = -1;
            for (int k = i+1; k < n; ++k) {
                if (w.bases[k] != complement(w.bases[i])) continue;
                counts.splits += n-k;
                int gain = table[i+1].values[k-i-1] + B
                    + (w.target[i] != '(') - (w.target[i] != '.')
                    + (w.target[k] != ')') - (w.target[k] != '.');
                // For k0 < k, the verified skip inequalities imply
                // D(k0+1,j) >= D(k+1,j). A previous partner with greater
                // or equal gain therefore covers every j for this partner.
                if (gain <= record) continue;
                record = gain;
                ++counts.retained;
                dominates(table[i],i,table[k+1],k+1,gain,counts);
            }
        }
        std::cin >> std::ws;
        require(std::cin.eof(), "trailing data");
        int upper = table[0].values[n]+allDots;
        require(upper == pairs*B, "root upper bound does not certify uniqueness");
        std::cout << h[0] << ',' << h[1] << ',' << h[2] << " upper=" << upper
                  << " compatible_splits=" << counts.splits << " retained_partners=" << counts.retained
                  << " affine_runs=" << counts.runs << " corner_checks=" << counts.comparisons << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
