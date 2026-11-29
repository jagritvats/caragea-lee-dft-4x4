"""
companion_audit.py: exact Python/FLINT audit for the companion note companion/paper.tex
("Non-Sidon 4x4 Principal Minors, Galois-Splitting Prime-Ideal Lifting, and Explicit
Four-Prime Orders for the Caragea-Lee Conjecture").

All arithmetic is exact (integers, sympy polynomials, python-flint nmod_poly/nmod_mat);
no floating point is used. Every check raises CertificateError on failure, and the
script then exits with status 1. The checks do not use assert, so `python -O` does not
disable them.

  [1] Section 2, Theorem 2.2 (non-Sidon 4x4 principal minors):
      - non-Sidon 4-set (|S+S| <= 9) <=> 3-AP, additive quadruple or antipodal pair,
        checked exhaustively for 11 square-free N <= 30 (Lemma 2.1);
      - Proposition 2.4: symbolic identities for A, B, |B|^2 - |A|^2 and B|_{u=w^k};
      - Proposition 2.5: the parallelogram determinant identity, and exact
        Z[x]/(Phi_N(x)) evaluation of all 520 parallelograms for square-free N | 30;
      - Proposition 2.6: the antipodal determinant identities.
  [2] Section 3, Theorem 3.1(2): the splitting index [G : <G^2, -1>] formula for all
      square-free 2 <= m <= 100, and the exception list {2} U {q, 2q : q = 3 mod 4}.
  [3] Section 4, Theorem 4.1:
      - checks of all 2^m - 1 nonempty subsets for the Galois-splitting certificates
        (m, p, w) = (10, 31, 29), (13, 131, 112), (13, 313, 249);
      - norm computation over all 74 D_10-orbits with 2 <= k <= 8 (no complementarity
        shortcut): the norm-bad primes of F_10 are {3, 11, 31}.
  [4] Section 5, Theorem 5.1 (N = 110):
      - singular subsets of F_10(w) over F_11 for the 4 prime ideals above 11
        (w in {2, 6, 7, 8});
      - B_7 = (-3*B_3 + 8)^c, and B_3^c is nonsingular;
      - the quadratic form Q_{B_3}(0, x, y) = 10x^2 + 9xy + 6y^2 (disc 6, (6/11) = -1)
        and its zero set over F_11^3;
      - the three obstructions, by exact determinants in F_11[pi].
  [5] Section 6, Theorem 6.1 and Tables 2-3:
      - Burnside orbit counts for m = 30 (|G| = 120: 5,148,671; |G| = 240: 2,574,541)
        and sum_{k=2}^{15} C(30, k) = 614,429,641;
      - irreducibility and Phi_m divisibility of every polynomial modulus of Table 2;
      - every singular witness from scan_30p_minimality.cpp (31 witnesses, all primes
        7 <= p <= 47, all prime-ideal classes above p).

Run:      python -B -W error companion_audit.py   (requirements: ../../requirements.txt)
Runtime:  a few seconds.
"""

import itertools
import math
import sys
import flint
import sympy as sp
from sympy.polys.matrices import DomainMatrix


class CertificateError(Exception):
    """Raised when a certificate check fails."""


def check(cond, msg="certificate check failed"):
    """Explicit certificate check (independent of assert and of python -O)."""
    if not cond:
        raise CertificateError(msg)


def audit_nonsidon_4x4():
    print("\n[1] Section 2: non-Sidon 4x4 principal minors (Theorem 2.2)")
    # 1a. Verify combinatorial equivalence:
    #     non-Sidon 4-set (|S+S| <= 9) <=> 3-AP OR additive quadruple OR antipodal pair (N even, y-x = N/2)
    for N in [5, 6, 7, 10, 11, 13, 14, 15, 21, 22, 30]:
        for S in itertools.combinations(range(N), 4):
            sums = {(a + b) % N for i, a in enumerate(S) for b in S[i:]}
            non_sidon = (len(sums) < 10)
            has_3ap = any((2 * b - a - c) % N == 0
                          for a, b, c in itertools.permutations(S, 3))
            s0, s1, s2, s3 = S
            has_quad = ((s0 + s3 - s1 - s2) % N == 0
                        or (s0 + s2 - s1 - s3) % N == 0
                        or (s0 + s1 - s2 - s3) % N == 0)
            has_antipodal = (N % 2 == 0) and any((b - a) % N == N // 2
                                                 for a, b in itertools.combinations(S, 2))
            check(non_sidon == (has_3ap or has_quad or has_antipodal), f"Equivalence failed at N={N}, S={S}")
    print("  [PASS] Non-Sidon 4-set <=> 3-AP, additive quadruple or antipodal pair: checked for 11 square-free N <= 30.")

    # 1b. Part 1 (3-AP + arbitrary element): exact symbolic identities
    w, u, v = sp.symbols('w u v')
    M_3ap = sp.Matrix([
        [1, 1, 1, 1],
        [1, w, w**2, u],
        [1, w**2, w**4, u**2],
        [1, u, u**2, v],
    ])
    det_poly = sp.Poly(sp.expand(M_3ap.det()), v)
    A = sp.factor(det_poly.nth(1))
    B = sp.factor(det_poly.nth(0))
    check(sp.simplify(A - w * (w - 1)**3 * (w + 1)) == 0)
    B_expected = -(w - 1) * (u**4 - 2 * u**3 * (w + 1) + u**2 * (w**3 + w**2 + 3 * w + 1)
                             - 2 * u * (w**3 + w**2) + w**4)
    check(sp.simplify(B - B_expected) == 0)
    diff_sq = sp.factor(sp.together(B * B.subs({w: 1/w, u: 1/u}) - A * A.subs({w: 1/w, u: 1/u})))
    diff_expected = -((u - 1)**2 * (u - w)**4 * (u - w**2)**2 * (w - 1)**2) / (u**4 * w**5)
    check(sp.simplify(diff_sq - diff_expected) == 0)
    for k in (0, 1, 2):
        check(sp.simplify(B.subs(u, w**k) + w**(k * k) * A) == 0)
    print("  [PASS] Case (i) (3-AP plus one element): identities for A, B, |B|^2-|A|^2, B|_{u=w^k}.")

    # 1c. Part 2 (Additive quadruple / parallelogram): exact symbolic identity
    t = sp.Symbol('t')
    M_par = sp.Matrix([
        [1, 1, 1, 1],
        [1, u, t, u * t],
        [1, t, v, v * t],
        [1, u * t, v * t, u * v * t**2],
    ])
    expr_par = u * v * t**2 * ((2 - u - 1/u) * (2 - v - 1/v) - (2 - t - 1/t)**2)
    check(sp.simplify(M_par.det() - expr_par) == 0)
    print("  [PASS] Case (ii) (additive quadruple): determinant identity.")

    # 1d. Part 3 (Antipodal pair {0, m, a, b} in Z/2mZ): exact symbolic identities
    # Case 1 (a, b both even): det = -2 * det F_{2m}[{0, a, b}]
    M_anti_ee = sp.Matrix([
        [1, 1, 1, 1],
        [1, -1, 1, 1],
        [1, 1, u, t],
        [1, 1, t, v],
    ])
    M_3x3 = sp.Matrix([
        [1, 1, 1],
        [1, u, t],
        [1, t, v],
    ])
    check(sp.simplify(M_anti_ee.det() + 2 * M_3x3.det()) == 0)
    # Case 3 (a even, b odd -> zeta^{b^2} = -v): det = 2 * ((u - 1)*(v - 1) + (t - 1)^2)
    M_anti_eo = sp.Matrix([
        [1, 1, 1, 1],
        [1, -1, 1, -1],
        [1, 1, u, t],
        [1, -1, t, -v],
    ])
    check(sp.simplify(M_anti_eo.det() - 2 * ((u - 1) * (v - 1) + (t - 1)**2)) == 0)
    print("  [PASS] Case (iii) (antipodal pair {0, m, a, b} in Z/2mZ): determinant identities.")

    # 1e. Exact evaluation in Z[x]/(Phi_N(x)) of every parallelogram for square-free N | 30.
    x = sp.Symbol('x')
    total_checked = 0
    for N in [5, 6, 10, 15, 30]:
        phi = sp.Poly(sp.cyclotomic_poly(N, x), x, domain='ZZ')
        pows = [sp.Poly(1, x, domain='ZZ')]
        xp = sp.Poly(x, x, domain='ZZ')
        for _ in range(1, N):
            pows.append((pows[-1] * xp) % phi)
        count_N = 0
        for a in range(1, N):
            for b in range(a + 1, N):
                ab_sum = (a + b) % N
                if ab_sum in (0, a, b):
                    continue
                count_N += 1
                # Compute (2 - u - u^{-1})(2 - v - v^{-1}) - (2 - t - t^{-1})^2 mod Phi_N(x)
                two = sp.Poly(2, x, domain='ZZ')
                ua = pows[(a * a) % N]
                ua_inv = pows[(-a * a) % N]
                vb = pows[(b * b) % N]
                vb_inv = pows[(-b * b) % N]
                tab = pows[(a * b) % N]
                tab_inv = pows[(-a * b) % N]
                val = (((two - ua - ua_inv) * (two - vb - vb_inv)) - (two - tab - tab_inv)**2) % phi
                check(not val.is_zero, f"vanishing parallelogram minor at N={N}, a={a}, b={b}")
        total_checked += count_N
    check(total_checked == 520, f"Expected 520 parallelograms, got {total_checked}")
    print(f"  [PASS] All {total_checked} parallelograms for square-free N | 30 are nonzero in Z[x]/(Phi_N(x)).")


def audit_splitting_index():
    print("\n[2] Section 3: splitting index formula (Theorem 3.1(2))")
    exceptions = []
    for m in range(2, 101):
        facs = sp.factorint(m)
        if any(e > 1 for e in facs.values()):
            continue
        G = [u for u in range(1, m) if math.gcd(u, m) == 1]
        H = {(u * u) % m for u in G}
        H_neg = H | {(-h) % m for h in H}
        actual_idx = len(G) // len(H_neg)
        odd_primes = [q for q in facs if q > 2]
        r = len(odd_primes)
        if r == 0:
            formula_idx = 1
        elif all(q % 4 == 1 for q in odd_primes):
            formula_idx = 1 << r
        else:
            formula_idx = 1 << (r - 1)
        check(actual_idx == formula_idx, f"Splitting index mismatch at m={m}: {actual_idx} vs {formula_idx}")
        if actual_idx == 1:
            exceptions.append(m)
    expected_exc = [m for m in range(2, 101)
                    if all(e == 1 for e in sp.factorint(m).values())
                    and (m == 2
                         or (sp.isprime(m) and m % 4 == 3)
                         or (m % 2 == 0 and sp.isprime(m // 2) and (m // 2) % 4 == 3))]
    check(exceptions == expected_exc)
    print("  [PASS] Splitting index [G : <G^2, -1>] matches the formula for all square-free 2 <= m <= 100.")
    print(f"         Moduli m <= 100 without splitting: {exceptions}")


def audit_families():
    print("\n[3] Section 4: families mp and certificates (Theorem 4.1)")
    # 3a. Rank of every one of the 2^m - 1 nonempty principal submatrices (no symmetry reduction).
    for m, p, w in [(10, 31, 29), (13, 131, 112), (13, 313, 249)]:
        check(pow(w, m, p) == 1)
        for d in range(1, m):
            if m % d == 0:
                check(pow(w, d, p) != 1)
        pows = [pow(w, e, p) for e in range(m)]
        checked = 0
        for k in range(1, m + 1):
            for S in itertools.combinations(range(m), k):
                M = flint.nmod_mat(k, k, [pows[(i * j) % m] for i in S for j in S], p)
                check(M.rank() == k)
                checked += 1
        check(checked == (1 << m) - 1)
        print(f"  [PASS] (m={m}, p={p}, w={w}): all 2^{m}-1={checked} principal minors nonzero mod p, so P({m*p}) holds.")

    # 3b. Norms of all D_10-orbit minors with 2 <= k <= 8 for m = 10 (no complementarity shortcut).
    x = sp.Symbol('x')
    phi10 = sp.Poly(sp.cyclotomic_poly(10, x), x, domain='ZZ')
    phi10_q = sp.Poly(phi10.as_expr(), x, domain='QQ')
    pows_q = [sp.Poly(1, x, domain='QQ')]
    xp = sp.Poly(x, x, domain='QQ')
    for _ in range(1, 10):
        pows_q.append((pows_q[-1] * xp) % phi10_q)
    seen = set()
    reps = []
    for k in range(2, 9):
        for comb in itertools.combinations(range(10), k):
            if 0 not in comb:
                continue
            fs = frozenset(comb)
            if fs in seen:
                continue
            for t in range(10):
                seen.add(frozenset((c + t) % 10 for c in comb))
                seen.add(frozenset((-c + t) % 10 for c in comb))
            reps.append(comb)
    check(len(reps) == 74)
    bad10 = set()
    for S in reps:
        k = len(S)
        M = [[pows_q[(i * j) % 10] for j in S] for i in S]
        det = sp.Poly(1, x, domain='QQ')
        for i in range(k):
            piv = next(r for r in range(i, k) if not M[r][i].is_zero)
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
            pv = M[i][i]
            det = (det * pv) % phi10_q
            if i == k - 1:
                break
            inv_p = sp.invert(pv, phi10_q)
            for r in range(i + 1, k):
                if not M[r][i].is_zero:
                    fac = (M[r][i] * inv_p) % phi10_q
                    for c in range(i + 1, k):
                        M[r][c] = (M[r][c] - fac * M[i][c]) % phi10_q
        det_z = sp.Poly(det.as_expr(), x, domain='ZZ')
        norm = abs(int(sp.resultant(phi10, det_z, x)))
        for p in sp.factorint(norm):
            if 10 % p != 0:
                bad10.add(p)
    check(sorted(bad10) == [3, 11, 31])
    print(f"  [PASS] Norms over all 74 D_10-orbits (2 <= k <= 8): norm-bad primes = {sorted(bad10)}.")


def audit_n110():
    print("\n[4] Section 5: N = 110 (Theorem 5.1)")
    p = 11
    m = 10
    # 4a. Singular subsets containing 0 for each of the 4 roots of Phi_10 mod 11.
    counts = {}
    for w in [2, 6, 7, 8]:
        pows = [pow(w, e, p) for e in range(m)]
        bad = []
        for k in range(2, 9):
            for S in itertools.combinations(range(m), k):
                if 0 not in S:
                    continue
                M = flint.nmod_mat(k, k, [pows[(i * j) % m] for i in S for j in S], p)
                if M.rank() < k:
                    bad.append((k, S))
        counts[w] = (len(bad), sorted(set(k for k, _ in bad)))
    check(counts == {2: (20, [3, 7]), 6: (20, [3, 7]), 7: (40, [4, 6]), 8: (40, [4, 6])})
    print(f"  [PASS] Singular subsets (count, sizes) for the 4 prime ideals above 11: {counts}.")

    # 4b. At w = 2: B_3 and B_7 = (-3*B_3 + 8)^c are singular, the plain complement B_3^c is not.
    w = 2
    pows = [pow(w, e, p) for e in range(m)]
    B3 = (0, 1, 3)
    B3_comp = tuple(i for i in range(10) if i not in B3)
    B7 = (0, 1, 2, 3, 4, 6, 7)
    B7_comp = tuple(i for i in range(10) if i not in B7)
    check(set(B7_comp) == {(-3 * x + 8) % 10 for x in B3})
    M_B3 = flint.nmod_mat(3, 3, [pows[(i * j) % 10] for i in B3 for j in B3], p)
    M_B3c = flint.nmod_mat(7, 7, [pows[(i * j) % 10] for i in B3_comp for j in B3_comp], p)
    M_B7 = flint.nmod_mat(7, 7, [pows[(i * j) % 10] for i in B7 for j in B7], p)
    check(M_B3.rank() == 2 and M_B3c.rank() == 7 and M_B7.rank() == 6)
    print("  [PASS] At w=2: rank(B_3)=2, rank(B_3^c)=7 (nonsingular), rank(B_7)=6, B_7 = (-3*B_3+8)^c.")

    # 4c. Q_{B_3} is anisotropic; its zero set over all 11^3 single-fiber B_3 subsets.
    ns, nul = M_B3.nullspace()
    check(nul == 1)
    v = [int(ns[i, 0]) for i in range(3)]
    # Check Q_{B_3}(0, x, y) = 10x^2 + 9xy + 6y^2 mod 11 (up to nonzero scalar square)
    A_q = (pows[(B3[1] * B3[1]) % 10] * v[1] * v[1]) % p
    B_q = (2 * pows[(B3[1] * B3[2]) % 10] * v[1] * v[2]) % p
    C_q = (pows[(B3[2] * B3[2]) % 10] * v[2] * v[2]) % p
    disc = (B_q * B_q - 4 * A_q * C_q) % p
    check((A_q, B_q, C_q) == (10, 9, 6) and disc == 6 and pow(disc, 5, 11) == 10)
    # Exhaustively over F_11^3: Q_{B_3}(j0, j1, j2) == 0 mod 11 <=> j0 == j1 == j2.
    for j0 in range(11):
        for j1 in range(11):
            for j2 in range(11):
                jj = (j0, j1, j2)
                qval = sum(pows[(B3[a] * B3[b]) % 10] * v[a] * v[b] * jj[a] * jj[b]
                           for a in range(3) for b in range(3)) % 11
                check((qval == 0) == (j0 == j1 == j2))
    print("  [PASS] Q_{B_3}(0,x,y)=10x^2+9xy+6y^2 (disc=6, (6/11)=-1); Q_{B_3} vanishes iff j_0=j_1=j_3 (all 11^3 cases).")

    # 4d. Exact pi-adic valuations in GF(11)[pi] for the 3 obstructions.
    R = sp.Symbol('pi')
    K = sp.GF(11)[R]

    def det_GF11_pi(I_list):
        k = len(I_list)
        rows = []
        for (i1, j1) in I_list:
            row = []
            for (i2, j2) in I_list:
                c = pows[(i1 * i2) % 10]
                e = (j1 * j2) % 11
                poly = sp.Poly(c * (1 + R)**e, R, domain=sp.GF(11))
                row.append(K.from_sympy(poly.as_expr()))
            rows.append(row)
        DM = DomainMatrix(rows, (k, k), K)
        dp = sp.Poly(K.to_sympy(DM.det()), R, domain=sp.GF(11))
        if dp.is_zero:
            return None, []
        cs = [int(c) % 11 for c in dp.all_coeffs()[::-1]]
        val = next(i for i, c in enumerate(cs) if c != 0)
        return val, cs

    # Obstruction 1: isotropic B_7 witness (E=0, c0=c1=0, v_pi=2)
    I7_iso = list(zip(B7, [0, 1, 1, 1, 0, 0, 0]))
    v7, cs7 = det_GF11_pi(I7_iso)
    check(v7 == 2 and cs7[0] == 0 and cs7[1] == 0 and cs7[2] == 8)
    # Obstruction 2: constant-fiber B_3 x {0} (det == 0 mod 11, exact v_11 = 1 => v_P = 10)
    v3c, _ = det_GF11_pi([(0, 0), (1, 0), (3, 0)])
    check(v3c is None)
    # Obstruction 3: non-product 2-level T0={0,1,2,3}, T1=B_3 (E=3, det == 0 mod 11 => v_P >= 10)
    I2lvl = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)]
    v2l, _ = det_GF11_pi(I2lvl)
    check(v2l is None)
    print("  [PASS] The 3 second-order obstructions for N=110, exact in GF(11)[pi]:")
    print("         (1) Isotropic Q_{B_7}: v_pi = 2 (c_0=c_1=0, c_2=8 mod 11);")
    print("         (2) Constant-fiber B_3: det == 0 mod 11 (exact v_P = 10);")
    print("         (3) 2-level non-product (E=3): det == 0 mod 11 (v_P >= 10 > E + 6).")


def audit_4prime():
    print("\n[5] Section 6: four-prime orders, minimality for 7 <= p <= 47, 2- and 3-prime orders (Theorem 6.1)")
    # 5a. Burnside orbit counts and subset sum for m = 30.
    expected_subsets = sum(math.comb(30, k) for k in range(2, 16))
    check(expected_subsets == 614429641)
    for name, units, expected_orbits in [
        ("|G|=120 (u^2=1)", [1, 11, 19, 29], 5148671),
        ("|G|=240 (AGL(1,30))", [1, 7, 11, 13, 17, 19, 23, 29], 2574541),
    ]:
        total_fix = 0
        for u in units:
            for t in range(30):
                # Cycle lengths of x -> (u*x + t) mod 30
                vis = [False] * 30
                cycles = []
                for s in range(30):
                    if not vis[s]:
                        c = 0
                        cur = s
                        while not vis[cur]:
                            vis[cur] = True
                            cur = (u * cur + t) % 30
                            c += 1
                        cycles.append(c)
                # DP for subsets of size 2..15 fixed by this permutation
                dp = [0] * 16
                dp[0] = 1
                for cl in cycles:
                    for sz in range(15, cl - 1, -1):
                        dp[sz] += dp[sz - cl]
                total_fix += sum(dp[2:16])
        G_sz = 30 * len(units)
        check(total_fix % G_sz == 0)
        orbits = total_fix // G_sz
        check(orbits == expected_orbits, f"{name}: got {orbits}, expected {expected_orbits}")
    print("  [PASS] Burnside orbit counts: |G|=120 -> 5,148,671; |G|=240 -> 2,574,541; subsets = 614,429,641.")

    # 5b. FLINT irreducibility and Phi_m divisibility checks for every modulus of Table 2.
    x = sp.Symbol('x')
    proved_polys = [
        ("N=1590 (30*53)", 30, 53, [1, 33, 51, 21, 1]),
        ("N=323 (17*19)", 17, 19, [1, 7, 9, 10, 15, 10, 9, 7, 1]),
        ("N=391 (17*23)", 17, 23, [1] * 17),
        ("N=437 (19*23)", 19, 23, [22, 10, 2, 11, 8, 13, 14, 21, 11, 1]),
        ("N=286 (22*13)", 22, 13, [1, 12, 1, 12, 1, 12, 1, 12, 1, 12, 1]),
        ("N=253 (23*11)", 23, 11, [1] * 23),
    ]
    for label, m, p, coeffs in proved_polys:
        check(sp.isprime(p))
        phi_c = [int(c) % p for c in reversed(sp.Poly(sp.cyclotomic_poly(m, x), x, domain='ZZ').all_coeffs())]
        phi_f = flint.nmod_poly(phi_c, p)
        f = flint.nmod_poly(coeffs, p)
        _, facs = f.factor()
        check(len(facs) == 1 and facs[0][1] == 1, f"not irreducible: {label}")
        check((phi_f % f) == 0, f"does not divide Phi_{m}: {label}")
    check(sp.isprime(100000081) and (100000081 % 30 == 1))
    print("  [PASS] All 6 polynomial moduli are irreducible and divide Phi_m(x) mod p; p=100000081 is prime, = 1 mod 30.")

    # 5c. Re-check every singular witness from scan_30p_minimality.cpp (7 <= p <= 47).
    # Entries: (p, factor of Phi_30 mod p as coefficients from x^0 up, direction, S);
    # direction 1 means w = x, direction -1 means w = x^{-1} = x^29.
    phi30_c = [int(c) for c in reversed(sp.Poly(sp.cyclotomic_poly(30, x), x, domain='ZZ').all_coeffs())]
    witnesses = [
        (7,  [4, 6, 2, 3, 1],    -1, (0,1,2,3,5,6,7,8,10,11,12,16,17,21,25)),
        (11, [4, 2, 1],          -1, (0,2,3,6,7,8,10,12,18,24)),
        (11, [3, 6, 1],           1, (0,2,3,6,7,8,10,12,18,24)),
        (11, [5, 7, 1],          -1, (0,2,3,5,7,9,12,14,21,23)),
        (11, [9, 8, 1],           1, (0,1,2,3,4,5,7,8,9,11,12,16,17,23,24)),
        (13, [9, 12, 3, 4, 1],    1, (0,1,2,3,5,6,9,10,11,12,15,18,23)),
        (17, [1, 12, 15, 6, 1],  -1, (0,1,3,4,6,7,9,12,13,18,23)),
        (19, [7, 2, 1],           1, (0,1,2,3,4,9,10,13,15,21,24)),
        (19, [11, 3, 1],          1, (0,1,2,5,6,7,10,12,21)),
        (19, [7, 6, 1],           1, (0,1,2,3,4,5,6,8,9,11,14,21,22)),
        (19, [11, 9, 1],         -1, (0,2,3,6,9)),
        (23, [1, 17, 21, 7, 1],   1, (0,1,2,3,4,5,10,12,13,15,20,21,22)),
        (29, [1, 4, 1],           1, (0,1,4,8,9,13,14,21,22)),
        (29, [1, 14, 1],          1, (0,2,3,4,5,6,8)),
        (29, [1, 20, 1],          1, (0,1,3,5,7,9,10,11,12,16,22,23)),
        (29, [1, 21, 1],          1, (0,1,7,8)),
        (31, [7, 1],              1, (0,1,5,7,14,22)),
        (31, [9, 1],             -1, (0,1,4)),
        (31, [10, 1],            -1, (0,1,3)),
        (31, [14, 1],             1, (0,1,2,3,4,5,6,14,22)),
        (31, [18, 1],             1, (0,1,2,4,5,6)),
        (31, [19, 1],             1, (0,1,2,4,5,6)),
        (31, [20, 1],             1, (0,1,2,3,4,5,6,14,22)),
        (31, [28, 1],             1, (0,1,3)),
        (37, [26, 36, 10, 11, 1],-1, (0,3,6,8,9,11,12,15,17,18,20,24)),
        (41, [16, 4, 1],          1, (0,1,3,5,7,9,11,14,15,21,22,24)),
        (41, [37, 23, 1],        -1, (0,1,4,5,6,7,10,13,14,15,21,22,24)),
        (41, [10, 25, 1],         1, (0,1,2,3,4,6,8,9,10,11,12,21)),
        (41, [18, 31, 1],        -1, (0,1,2,3,10,11,13,14,21,23)),
        (43, [36, 42, 6, 7, 1],   1, (0,1,3,6,7,8,12,15,16,18,19,20,22)),
        (47, [1, 38, 45, 10, 1],  1, (0,1,2,3,9,10,11,12,16,20,22)),
    ]
    for p, poly, direction, S in witnesses:
        f = flint.nmod_poly(poly, p)
        phi_f = flint.nmod_poly([c % p for c in phi30_c], p)
        check((phi_f % f) == 0)
        _, facs = f.factor()
        check(len(facs) == 1 and facs[0][1] == 1)
        d = len(poly) - 1
        w = flint.nmod_poly([(-poly[0]) % p], p) if d == 1 else flint.nmod_poly([0, 1], p)
        if direction == -1:
            # w^{29} mod f
            cur = flint.nmod_poly([1], p)
            for _ in range(29):
                cur = (cur * w) % f
            w = cur
        pows = [flint.nmod_poly([1], p)]
        for _ in range(1, 30):
            pows.append((pows[-1] * w) % f)
        k = len(S)
        M = [[pows[(i * j) % 30] for j in S] for i in S]
        sing = False
        for i in range(k):
            piv = next((r for r in range(i, k) if M[r][i] != 0), -1)
            if piv == -1:
                sing = True
                break
            if piv != i:
                M[i], M[piv] = M[piv], M[i]
            _, inv_p, _ = M[i][i].xgcd(f)
            for r in range(i + 1, k):
                if M[r][i] != 0:
                    fc = (M[r][i] * inv_p) % f
                    for c in range(i + 1, k):
                        M[r][c] = (M[r][c] - fc * M[i][c]) % f
        check(sing, f"witness not singular at p={p}, poly={poly}, dir={direction}, S={S}")
    print(f"  [PASS] All {len(witnesses)} witnesses for the 12 primes 7 <= p <= 47 are singular (FLINT).")


def main():
    try:
        audit_nonsidon_4x4()
        audit_splitting_index()
        audit_families()
        audit_n110()
        audit_4prime()
    except CertificateError as exc:
        print(f"\nCERTIFICATE CHECK FAILED: {exc}", file=sys.stderr)
        return 1
    print("\ncompanion_audit.py: all checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
