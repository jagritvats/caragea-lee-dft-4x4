#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "cert_check.hpp"

// Exact 5x5 Normal-Basis Mobius Coordinate Content Verifier for F_m
// Subtracting row 0 and col 0 from F_m[{0, a, b, c, d}] gives the 4x4 symmetric matrix
// U_{ij} = zeta_m^{x_i x_j} - 1 (i, j in {1,2,3,4} corresponding to {a, b, c, d}).
// We pre-expand det(U) symbolic polynomial in 10 variables z_{ij} = zeta_m^{x_i x_j} (1 <= i <= j <= 4)
// once at startup, then evaluate its exact normal-basis content in Z[zeta_m] for all canonical
// 5-subsets {0,a,b,c,d} of Z/mZ (a | m, gcd(b,m), gcd(c,m), gcd(d,m) >= a).
// The run exits nonzero unless every content is positive and the set counts, max content and
// primes p not dividing m that divide some c5 match Table 2 of paper.tex.

struct Term10 {
    // exponents of the 10 variables: (1,1),(2,2),(3,3),(4,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)
    int w[10];
    int coeff;
};

static vector<Term10> det5_terms;

void build_det5_symbolic() {
    // Variables index map for 4x4 symmetric matrix Z[i][j]:
    int var_idx[4][4] = {
        {0, 4, 5, 6},
        {4, 1, 7, 8},
        {5, 7, 2, 9},
        {6, 8, 9, 3}
    };
    // Represent polynomial as map<array<int, 10>, int>
    map<array<int, 10>, int> poly;
    int perm[4] = {0, 1, 2, 3};
    do {
        // Compute sign of perm
        int inv = 0;
        for (int i = 0; i < 4; ++i)
            for (int j = i + 1; j < 4; ++j)
                if (perm[i] > perm[j]) inv++;
        int sgn = (inv % 2 == 0) ? 1 : -1;

        // Product over i=0..3 of (Z_{i, perm[i]} - 1): 2^4 = 16 sub-terms
        for (int mask = 0; mask < 16; ++mask) {
            array<int, 10> ex = {0};
            int sub_sgn = sgn;
            for (int i = 0; i < 4; ++i) {
                if ((mask >> i) & 1) {
                    ex[var_idx[i][perm[i]]]++;
                } else {
                    sub_sgn = -sub_sgn;
                }
            }
            poly[ex] += sub_sgn;
        }
    } while (next_permutation(perm, perm + 4));

    int l1_sum = 0;
    for (auto& kv : poly) {
        if (kv.second != 0) {
            Term10 t;
            for (int i = 0; i < 10; ++i) t.w[i] = kv.first[i];
            t.coeff = kv.second;
            det5_terms.push_back(t);
            l1_sum += abs(t.coeff);
        }
    }
    cout << "Symbolic 5x5 DFT principal minor expanded: " << det5_terms.size()
         << " distinct monomials, L1 norm of coefficients = " << l1_sum << endl;
    CERT_CHECK(l1_sum == 120);
}

struct Expected5 { long long checked; int max_c5; set<int> bad_primes; };

void check_m_5x5(int m, const Expected5& expect) {
    auto t0 = chrono::steady_clock::now();
    vector<int> primes;
    int tmp = m;
    for (int p = 2; p <= tmp; ++p) {
        if (tmp % p == 0) { primes.push_back(p); tmp /= p; }
    }
    vector<int> units;
    for (int j = 1; j < m; ++j) if (std::gcd(j, m) == 1) units.push_back(j);

    vector<int> mu_gcd(m);
    vector<vector<int>> matching_units(m);
    for (int e = 0; e < m; ++e) {
        int g = std::gcd(e, m);
        int om = 0;
        for (int p : primes) if (g % p == 0) om++;
        mu_gcd[e] = (om % 2 == 0) ? 1 : -1;
        for (int j : units) {
            if ((1LL * e * (e - j + m)) % m == 0) matching_units[e].push_back(j);
        }
    }

    vector<int> divs;
    for (int d = 1; d < m; ++d) if (m % d == 0) divs.push_back(d);
    vector<int> gcd_m(m);
    for (int x = 1; x < m; ++x) gcd_m[x] = std::gcd(x, m);

    vector<pair<int, int>> work;
    for (int a : divs) {
        for (int b = 1; b < m; ++b) {
            if (b != a && gcd_m[b] >= a) work.push_back({a, b});
        }
    }

    int n_terms = (int)det5_terms.size();
    long long checked = 0;
    int max_c5 = 1;
    set<int> bad_primes;

    #pragma omp parallel reduction(+:checked)
    {
        vector<int> exps(n_terms);
        int local_max = 1;
        set<int> local_bad;

        #pragma omp for schedule(dynamic, 4)
        for (int idx = 0; idx < (int)work.size(); ++idx) {
            int a = work[idx].first;
            int b = work[idx].second;
            for (int c = b + 1; c < m; ++c) {
                if (c == a || gcd_m[c] < a) continue;
                for (int d = c + 1; d < m; ++d) {
                    if (d == a || gcd_m[d] < a) continue;
                    checked++;
                    int v[10] = {
                        (a * a) % m, (b * b) % m, (c * c) % m, (d * d) % m,
                        (a * b) % m, (a * c) % m, (a * d) % m,
                        (b * c) % m, (b * d) % m, (c * d) % m
                    };
                    for (int s = 0; s < n_terms; ++s) {
                        // 64-bit accumulation with an explicit range guard (no int overflow).
                        long long e = 0;
                        for (int k = 0; k < 10; ++k) e += (long long)det5_terms[s].w[k] * v[k];
                        CERT_CHECK(e >= 0 && e <= 16LL * m * m);
                        exps[s] = (int)(e % m);
                    }
                    int g = 0;
                    // Fast unit sampling first
                    for (int s = 0; s < min(n_terms, 8) && g != 1; ++s) {
                        for (int j : matching_units[exps[s]]) {
                            long long sum = 0;
                            for (int t = 0; t < n_terms; ++t) {
                                long long e = exps[t];
                                if ((e * (e - j + m)) % m == 0) sum += (long long)det5_terms[t].coeff * mu_gcd[e];
                            }
                            CERT_CHECK(llabs(sum) <= 120);  // |coord| <= L1 norm of the coefficients
                            if (sum != 0) {
                                g = std::gcd(g, (int)llabs(sum));
                                if (g == 1) break;
                            }
                        }
                    }
                    if (g != 1) {
                        for (int j : units) {
                            long long sum = 0;
                            for (int t = 0; t < n_terms; ++t) {
                                long long e = exps[t];
                                if ((e * (e - j + m)) % m == 0) sum += (long long)det5_terms[t].coeff * mu_gcd[e];
                            }
                            CERT_CHECK(llabs(sum) <= 120);  // |coord| <= L1 norm of the coefficients
                            if (sum != 0) {
                                g = std::gcd(g, (int)llabs(sum));
                                if (g == 1) break;
                            }
                        }
                    }
                    CERT_CHECK(g > 0);
                    if (g > 1) {
                        local_max = max(local_max, g);
                        int rem = g;
                        for (int p = 2; p * p <= rem; ++p) {
                            if (rem % p == 0) {
                                if (m % p != 0) local_bad.insert(p);
                                while (rem % p == 0) rem /= p;
                            }
                        }
                        if (rem > 1 && m % rem != 0) local_bad.insert(rem);
                    }
                }
            }
        }
        #pragma omp critical
        {
            max_c5 = max(max_c5, local_max);
            bad_primes.insert(local_bad.begin(), local_bad.end());
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "m=" << setw(3) << m << ": checked=" << setw(8) << checked
         << " | max_c5=" << setw(3) << max_c5
         << " | time=" << fixed << setprecision(2) << sec << "s"
         << " | cont5_primes(p not| m): [";
    for (int p : bad_primes) cout << p << " ";
    cout << "]" << endl;
    CERT_CHECK(checked == expect.checked);
    CERT_CHECK(max_c5 == expect.max_c5);
    CERT_CHECK(bad_primes == expect.bad_primes);
}

int main() {
    build_det5_symbolic();
    CERT_CHECK(det5_terms.size() == 73);
    // {m, {canonical 5-sets, max c5, primes p not| m dividing some c5}} as in Table 2.
    const vector<pair<int, Expected5>> table = {
        {6, {4, 36, {}}},        {10, {60, 25, {3}}},      {11, {84, 11, {}}},
        {13, {165, 1, {}}},      {14, {240, 14, {}}},      {15, {296, 25, {}}},
        {17, {455, 1, {}}},      {19, {680, 1, {}}},       {21, {1004, 9, {}}},
        {22, {1260, 11, {}}},    {23, {1330, 1, {}}},      {26, {2244, 4, {}}},
        {30, {4712, 36, {}}},    {33, {4660, 11, {}}},     {34, {5520, 4, {}}},
        {35, {5541, 25, {}}},    {38, {7956, 4, {}}},      {39, {8056, 9, {}}},
        {42, {13840, 36, {}}},   {55, {23713, 25, {}}},    {66, {57300, 36, {}}},
        {70, {64988, 25, {3}}},  {77, {67990, 11, {}}},    {105, {208725, 25, {}}},
        {110, {258424, 25, {3}}}};
    for (const auto& [m, expect] : table) check_m_5x5(m, expect);
    cout << "All 25 base moduli verified against Table 2." << endl;
    return 0;
}
