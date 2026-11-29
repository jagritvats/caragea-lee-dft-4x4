#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "cert_check.hpp"

// Exact Mobius Coordinate Verifier in the normal integral Z-basis
//   B_M = {zeta_M^j : j in (Z/MZ)^*} of Z[zeta_M]
// across ALL FOUR primorials M_p = prod_{q < p} q in {6, 30, 210, 2310}
// for p in {5, 7, 11, 13}: the finite computation used in the proof of Theorem 4.2
// (P_{<=4}(N) for every square-free N). Exits nonzero if any check fails.
//
// Recall (Theorem 3.1): for any square-free M, any e in Z/MZ, and any j in (Z/MZ)^*,
//   coord_j(zeta_M^e) = mu(gcd(e, M))  if M | e*(e - j),  else 0.
// Moreover, for any m | M (with d = M / m) and T_0 subset Z/mZ, scaling by d embeds
// T_0 -> d*T_0 subset Z/MZ with c_m(Delta_m(T_0)) = c_M(Delta_M(d*T_0)).

struct PrimorialContext {
    int p_thresh;
    int M;
    vector<int> primes;
    vector<int> mu_gcd;
    vector<int> units_M;
    vector<vector<int>> matching_units;

    PrimorialContext(int p_th, int mod, const vector<int>& ps)
        : p_thresh(p_th), M(mod), primes(ps), mu_gcd(mod), matching_units(mod) {
        for (int j = 1; j < M; ++j) {
            if (std::gcd(j, M) == 1) units_M.push_back(j);
        }
        int expected_phi = 1;
        for (int q : primes) expected_phi *= (q - 1);
        CERT_CHECK((int)units_M.size() == expected_phi);

        for (int e = 0; e < M; ++e) {
            int g = std::gcd(e, M);
            int omega = 0;
            for (int q : primes) if (g % q == 0) omega++;
            mu_gcd[e] = (omega % 2 == 0) ? 1 : -1;

            for (int j : units_M) {
                if ((1LL * e * (e - j + M)) % M == 0) {
                    matching_units[e].push_back(j);
                }
            }
            CERT_CHECK(!matching_units[e].empty());
        }
    }

    inline int eval_coord(int j, int n_terms, const int* exps, const int* coeffs) const {
        int sum = 0;
        for (int s = 0; s < n_terms; ++s) {
            int e = exps[s];
            if ((1LL * e * (e - j + M)) % M == 0) {
                sum += coeffs[s] * mu_gcd[e];
            }
        }
        return sum;
    }

    int exact_content_in_Z_zeta(int n_terms, const int* exps, const int* coeffs) const {
        int g = 0;
        // Fast path: check basis units matching at least one exponent in the determinant
        for (int s = 0; s < n_terms; ++s) {
            for (int j : matching_units[exps[s]]) {
                int c = abs(eval_coord(j, n_terms, exps, coeffs));
                if (c != 0) {
                    g = std::gcd(g, c);
                    if (g == 1) return 1;
                }
            }
        }
        if (g == 1) return 1;
        // Fallback: check all phi(M) normal-basis elements
        for (int j : units_M) {
            int c = abs(eval_coord(j, n_terms, exps, coeffs));
            if (c != 0) {
                g = std::gcd(g, c);
                if (g == 1) return 1;
            }
        }
        return g;
    }
};

static inline bool is_sidon_4(int a, int b, int c, int M) {
    int s[4] = {0, a, b, c};
    int sums[10], cnt = 0;
    for (int i = 0; i < 4; ++i) {
        for (int j = i; j < 4; ++j) {
            int v = (s[i] + s[j]) % M;
            for (int k = 0; k < cnt; ++k) {
                if (sums[k] == v) return false;
            }
            sums[cnt++] = v;
        }
    }
    return true;
}

void verify_primorial(int p_thresh, int M, const vector<int>& primes,
                      long long expected_triples, const set<int>& expected_c4,
                      const set<int>& expected_c4_sidon) {
    auto t0 = chrono::steady_clock::now();
    PrimorialContext ctx(p_thresh, M, primes);

    vector<int> divs;
    for (int d = 1; d < M; ++d) if (M % d == 0) divs.push_back(d);

    // 1. Exhaustive 3x3 check across all canonical {0, a, b} in Z/MZ
    set<int> contents3;
    const int coeffs3[5] = {1, -1, -1, -1, 2};
    for (int a : divs) {
        int a2 = (a * a) % M;
        for (int b = 1; b < M; ++b) {
            if (b == a) continue;
            int b2 = (b * b) % M;
            int ab = (a * b) % M;
            int exps3[5] = {
                (a2 + b2) % M,
                a2,
                b2,
                (2 * ab) % M,
                ab
            };
            int c3 = ctx.exact_content_in_Z_zeta(5, exps3, coeffs3);
            CERT_CHECK(c3 > 0);
            CERT_CHECK(c3 % p_thresh != 0);
            contents3.insert(c3);
        }
    }

    // 2. Exhaustive 4x4 check across all canonical {0, a, b, c} in Z/MZ
    //    (a | M proper divisor, 1 <= b < c < M, b != a, c != a, gcd(b,M) >= a, gcd(c,M) >= a)
    const int coeffs4[17] = {
        1,
        -1, -1, -1,
        -1, -1, -1,
        2, 2, 2, 2,
        -2, -2, -2,
        1, 1, 1
    };

    vector<int> gcd_M(M);
    for (int x = 1; x < M; ++x) gcd_M[x] = std::gcd(x, M);

    vector<pair<int, int>> work;
    for (int a : divs) {
        for (int b = 1; b < M; ++b) {
            if (b != a && gcd_M[b] >= a) {
                work.push_back({a, b});
            }
        }
    }

    long long total_4x4_checked = 0;
    set<int> contents4_all;
    set<int> contents4_sidon;

    #pragma omp parallel reduction(+:total_4x4_checked)
    {
        set<int> local_all, local_sidon;
        bool local_has_one = false;
        bool local_has_sidon_one = false;

        #pragma omp for schedule(dynamic, 64)
        for (int idx = 0; idx < (int)work.size(); ++idx) {
            int a = work[idx].first;
            int b = work[idx].second;
            int a2 = (a * a) % M;
            int b2 = (b * b) % M;
            int ab = (a * b) % M;
            int a2_b2 = (a2 + b2) % M;
            int two_ab = (2 * ab) % M;

            for (int c = b + 1; c < M; ++c) {
                if (c == a || gcd_M[c] < a) continue;
                total_4x4_checked++;
                int c2 = (c * c) % M;
                int ac = (a * c) % M;
                int bc = (b * c) % M;
                int exps4[17] = {
                    (a2_b2 + c2) % M,
                    a2_b2,
                    (a2 + c2) % M,
                    (b2 + c2) % M,
                    (a2 + 2 * bc) % M,
                    (b2 + 2 * ac) % M,
                    (c2 + two_ab) % M,
                    (a2 + bc) % M,
                    (b2 + ac) % M,
                    (c2 + ab) % M,
                    (ab + ac + bc) % M,
                    (ab + ac) % M,
                    (ab + bc) % M,
                    (ac + bc) % M,
                    two_ab,
                    (2 * ac) % M,
                    (2 * bc) % M
                };
                int c4 = ctx.exact_content_in_Z_zeta(17, exps4, coeffs4);
                CERT_CHECK(c4 > 0);
                CERT_CHECK(c4 % p_thresh != 0);

                if (c4 == 1) {
                    local_has_one = true;
                    if (!local_has_sidon_one && is_sidon_4(a, b, c, M)) {
                        local_has_sidon_one = true;
                    }
                } else {
                    local_all.insert(c4);
                    if (is_sidon_4(a, b, c, M)) {
                        local_sidon.insert(c4);
                        #pragma omp critical
                        {
                            cout << "  [Sidon c4 > 1] M=" << M << " c4=" << c4
                                 << " at S={0," << a << "," << b << "," << c << "}" << endl;
                        }
                    }
                }
            }
        }
        #pragma omp critical
        {
            if (local_has_one) contents4_all.insert(1);
            if (local_has_sidon_one) contents4_sidon.insert(1);
            contents4_all.insert(local_all.begin(), local_all.end());
            contents4_sidon.insert(local_sidon.begin(), local_sidon.end());
        }
    }

    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "=== Primorial M_" << p_thresh << " = " << M
         << " (phi=" << ctx.units_M.size() << ", " << fixed << setprecision(2) << sec << "s) ===" << endl;
    cout << "  Canonical 4x4 triples checked: " << total_4x4_checked << endl;
    cout << "  {c3(T0)}:       {";
    bool first = true;
    for (int v : contents3) { if (!first) cout << ", "; cout << v; first = false; }
    cout << "}" << endl;
    cout << "  {c4(T0)} (all): {";
    first = true;
    for (int v : contents4_all) { if (!first) cout << ", "; cout << v; first = false; }
    cout << "}" << endl;
    cout << "  {c4(T0)} (Sidon): {";
    first = true;
    for (int v : contents4_sidon) { if (!first) cout << ", "; cout << v; first = false; }
    cout << "}" << endl;
    // Explicit certificate conditions (the stated spectra, and Sidon c4 = 1).
    CERT_CHECK(total_4x4_checked == expected_triples);
    CERT_CHECK(contents3 == (set<int>{1, 2, 3}));
    CERT_CHECK(contents4_all == expected_c4);
    CERT_CHECK(contents4_sidon == expected_c4_sidon);
    for (int v : contents3) CERT_CHECK(v % p_thresh != 0);
    for (int v : contents4_all) CERT_CHECK(v % p_thresh != 0);
    cout << "  Certificate: p = " << p_thresh << " does NOT divide any c3 or c4 on M_"
         << p_thresh << " = " << M << " (VERIFIED)." << endl;
}

int main() {
    auto t_start = chrono::steady_clock::now();
    cout << "Exact normal-basis Mobius content verification for Theorem 4.2 (four primorials)" << endl;
    verify_primorial(5,  6,    {2, 3},             7,       {6, 12},                   {});
    verify_primorial(7,  30,   {2, 3, 5},          678,     {1, 2, 3, 4, 5, 6, 12},    {1});
    verify_primorial(11, 210,  {2, 3, 5, 7},       50474,   {1, 2, 3, 4, 5, 6, 7, 12}, {1});
    verify_primorial(13, 2310, {2, 3, 5, 7, 11},   7439227, {1, 2, 3, 4, 5, 6, 7, 12}, {1});
    double total_sec = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    cout << "\nAll four primorials M in {6, 30, 210, 2310} verified in "
         << fixed << setprecision(2) << total_sec << "s." << endl;
    return 0;
}
