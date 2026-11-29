# The 4×4 Case of the Caragea–Lee Conjecture: Flag-Dependent Lifting and Normal-Basis Cyclotomic Contents

**Author:** Jagrit Vats (Independent Researcher, Bengaluru, India · [ORCID 0009-0007-6256-031X](https://orcid.org/0009-0007-6256-031X) · [github.com/jagritvats](https://github.com/jagritvats))  
**Repository:** [github.com/jagritvats/caragea-lee-dft-4x4](https://github.com/jagritvats/caragea-lee-dft-4x4)

This repository contains the manuscript `paper.tex` and the programs behind its computations: exact C++20 certifiers, independent Python/FLINT audits and cross-checks, and a small Lean 4.36.0 file checking arithmetic side-conditions. It also contains a companion note in `companion/`.

---

## Main results

| Result | Statement | Method |
| :--- | :--- | :--- |
| **4×4 case of the Caragea–Lee conjecture** (Theorem 4.2) | $\mathcal{P}_{\le 4}(N)$ holds for every square-free $N \ge 2$: every principal minor of $\mathcal{F}_N$ of order at most 4 is nonzero, and for $N\ge 4$ also every principal minor of order at least $N-4$ (Jacobi complementarity). | Flag-dependent lifting (Wang–Zhang, arXiv:2608.22119, Lemma 4.1 and Remark 4.2; a self-contained proof of the congruence is Lemma 2.1), the partition bound $\lvert T_r\rvert \le 2$ for $r\ge1$, and the Hadamard content bound ($p \le 13$) reduce everything to divisors of $2310$. `prove_4x4_all_sqfree.cpp` then computes all contents on $M_p \in \{6, 30, 210, 2310\}$ ($7$, $678$, $50{,}474$ and $7{,}439{,}227$ canonical sets; under one second). |
| **Normal-basis Möbius coordinates** (Theorem 3.1) | $\mathrm{coord}_j(\sum_s c_s \zeta_m^{e_s}) = \sum_{m \mid e_s(e_s - j)} c_s \mu(\gcd(e_s, m))$ in the basis $\{\zeta_m^j : j \in (\mathbb{Z}/m)^\times\}$, $m$ square-free. | Proof in the paper; cross-checked against exact FLINT division modulo $\Phi_m$ (`verify_mobius_coord_vs_flint.py`, `audit_all.py`). |
| **5×5 consequences and antipodal factorization** (Theorem 5.1) | $5\times5$ fiber-collision theorem; antipodal block factorization in even orders (families of orders 5–8); $\mathcal{P}_{\le 5}(mp)$ for all primes $p\nmid m$ for 25 base moduli $m$. | `prove_5x5_contents.cpp`, `audit_all.py`. |
| **Applications by exhaustive search** (Theorem 6.1) | $\mathcal{P}(357)$, $\mathcal{P}(483)$, $\mathcal{P}(777)$; $\mathcal{P}_{\le 14}(165)$ and $\mathcal{P}_{\ge 151}(165)$; first-order lifting obstructions at $N = 105$ and $N = 210$. | Lifting theorem of Caragea–Lee–Malikiosis–Pfander (arXiv:2505.24326, Thm. 1.4) at one prime ideal, with the hypothesis checked by exhaustive finite-field search: `prove_21p_deg6.cpp`, `prove_21p_orders.cpp`, `prove_165_exact.cpp`; witnesses re-checked in `audit_all.py`. |

The flag-dependent ("pointwise") choice of prime ideal is due to Wang–Zhang (Remark 4.2 of arXiv:2608.22119). The new ingredients here are the partition bound, the content bound, and the finite certificate on the divisors of 2310; together they give $\mathcal{P}_{\le 4}(N)$ for all square-free $N$. Wang–Zhang do not prove this; their unconditional results are $\mathcal{P}(10p)$, $\mathcal{P}(10pq)$ for all but finitely many $q$, and $\mathcal{P}(310)$.

---

## Reproducing the computations

The CI workflow (`.github/workflows/verify.yml`) runs everything below on every push.

### 1. C++20 certifiers (g++ with OpenMP; no external libraries)
```bash
for f in prove_4x4_all_sqfree prove_5x5_contents prove_21p_deg6 prove_21p_orders prove_165_exact; do
  g++ -O3 -std=c++20 -fopenmp -Wall -Wextra -DNDEBUG "$f.cpp" -o "$f" && ./"$f" || exit 1
done
```
Each program checks its certificate conditions with explicit `CERT_CHECK` tests (`cert_check.hpp`). These do not depend on `assert`, so `-DNDEBUG` cannot disable them. Any failed check prints the failed condition and exits with status 1. Approximate run times on a 24-thread desktop: 4×4 under 1 s, 5×5 under 1 s, the two `prove_21p_*` a few seconds, `prove_165_exact` about 20 s.

`prove_4x4_all_sqfree` checks the following for each primorial:
- the number of canonical sets;
- the exact content spectra $\{c_3\} = \{1,2,3\}$ and $\{c_4\}$ of Table 1;
- that $p \nmid c_3, c_4$;
- that every Sidon 4-set has content $c_4 = 1$.

### 2. Python audits and cross-checks (exact integer and FLINT arithmetic)
```bash
pip install -r requirements.txt
python -B -W error audit_all.py
python -B -W error verify_mobius_coord_vs_flint.py
python -B -W error crosscheck_content_spectra.py        # ~15 s; add --full-2310 for all 7.4M canonical sets at M=2310 (~6 min)
```
- `audit_all.py` independently audits the following:
  - the partition bound;
  - the Möbius reconstruction modulo $\Phi_m$;
  - the primorial tables for $M = 6, 30, 210$;
  - $c_3$ and $c_4$ for the 25 base moduli;
  - the antipodal identities;
  - the $\Phi_{21}$ factors for $N \in \{357, 483, 777\}$;
  - every obstruction witness at $N \in \{105, 165, 210\}$.
- `crosscheck_content_spectra.py` is a cross-check, not part of the certificate. It recomputes the 3×3 and 4×4 content spectra without the Möbius formula and without the hand-expanded determinant: each determinant is expanded by the Leibniz formula, reduced modulo $\Phi_M(x)$ with python-flint, and the content is the gcd of the power-basis coefficients. Coverage:
  - $M = 6, 30$: all subsets;
  - $M = 210$: all canonical sets plus random 4-subsets;
  - $M = 2310$: a random sample by default, and all canonical sets with `--full-2310`.

  All runs reproduce Table 1 exactly.

### 3. Lean 4.36.0 (core library only, toolchain pinned in `lean-toolchain`)
```bash
python tools/audit_lean_axioms.py CarageaLee4x4.lean companion/CarageaLeeNonSidon.lean
```
The script does three things:
1. It type-checks each file.
2. It rejects `sorry`, `admit`, `native_decide` and `axiom` declarations.
3. It prints `#print axioms` for **every** theorem in both files (15 and 76 theorems, including `private` ones), and requires that only `propext`, `Classical.choice` and `Quot.sound` occur.

**Scope of the Lean files.** Lean checks only the following arithmetic side-conditions.

- `CarageaLee4x4.lean` has 15 theorems. Each is a statement about natural numbers, proved by `omega`/`decide`. They cover:
  - the partition bounds for $\lvert I\rvert \le 5$ and the $5\times5$ fiber-collision reduction;
  - $m$ square-free and $m \mid x^2 \Rightarrow m \mid x$;
  - $a^2+b^2 = 2ab+(b-a)^2$, and $m \nmid (b-a)^2$ for $0\le a<b<m$;
  - a coprime-factor disjointness fact behind $m \mid e(e-j)$;
  - the thresholds $3^3<7^2$, $4^4<17^2$ and $5^5<59^2$, and that the primes with $p^2\le 4^4$ are exactly $\{2,3,5,7,11,13\}$;
  - two antipodal size and parity facts;
  - the orbit-sum identity for $m=33$.

  None of these statements is about DFT minors or cyclotomic fields.
- `companion/CarageaLeeNonSidon.lean` checks, over an arbitrary commutative ring:
  - the polynomial identities used in the companion note: the 3-term AP $4\times4$ determinant expansion, the unit-modulus identity and the antipodal $4\times 4$ identities;
  - the $N=110$ quadratic form over `Fin 11` and `Int`.

The algebraic number theory is proved in `paper.tex` and is not formalized. This includes the lifting congruence, the Frobenius identity, the unramified Dedekind intersection, Galois-embedding invariance and Hadamard's inequality.

---

## Contents

- `paper.tex`: manuscript.
- `prove_4x4_all_sqfree.cpp`: exact certifier for Theorem 4.2 on $M_p \in \{6, 30, 210, 2310\}$.
- `prove_5x5_contents.cpp`: exact $5\times 5$ content certifier for the 25 base moduli (Table 2).
- `prove_21p_deg6.cpp`, `prove_21p_orders.cpp`, `prove_165_exact.cpp`: exhaustive finite-field searches for $\mathcal{P}(357)$, $\mathcal{P}(483)$, $\mathcal{P}(777)$ and $\mathcal{P}_{\le 14}(165)$.
- `cert_check.hpp`: explicit certificate-check macro shared by the C++ programs.
- `audit_all.py`: independent Python/FLINT audit.
- `verify_mobius_coord_vs_flint.py`: Möbius formula vs. FLINT division on 13,000 sampled $4\times 4$ minors.
- `crosscheck_content_spectra.py`: independent cross-check of the content spectra (not a certificate).
- `CarageaLee4x4.lean`, `lean-toolchain`, `tools/audit_lean_axioms.py`: Lean side-conditions and the axiom audit.
- `companion/`: companion note (`paper.tex`, `CarageaLeeNonSidon.lean`, `README.md`) and its programs in `companion/code/`; see `companion/README.md`.
- `.github/workflows/verify.yml`: CI.
- `CITATION.cff`, `.zenodo.json`, `LICENSE`, `requirements.txt`: metadata.

## License

MIT License, Copyright (c) 2026 Jagrit Vats. See [LICENSE](LICENSE).
