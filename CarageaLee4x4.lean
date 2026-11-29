/-
  CarageaLee4x4.lean
  Lean 4.36.0, core library only (no Mathlib, no `sorry`, no `native_decide`, no axioms
  declared). Lean checks the following arithmetic side-conditions used in paper.tex
  (15 theorems about natural numbers, proved by `omega`/`decide`).

  Scope: none of these statements is about DFT minors or cyclotomic fields. They are:
    1. The nested fiber-flag partition bounds for |I| <= 5 (Lemma 2.2(i), Theorem 5.1(1)).
    2. The square-free non-divisibility theorem (m square-free & m | x^2 -> m | x) and
       the 2x2 DFT exponent identity a^2 + b^2 = 2ab + (b-a)^2 backing Lemma 2.2(ii).
    3. The coprime-factor disjointness lemma behind the normal-basis Mobius coordinate
       divisibility condition m | e(e - j) (Theorem 3.1(1)).
    4. The exact Hadamard prime thresholds (3^3 < 7^2, 4^4 < 17^2, 5^5 < 59^2) and
       exact prime exhaustion {2, 3, 5, 7, 11, 13} for p^2 <= 4^4 (Theorem 3.1(3), Theorem 4.2).
    5. The antipodal block-factorization dimension & parity-sign lemmas (Theorem 5.1(2)).
    6. The exact subset-sum completeness identity for m = 33 (Theorem 6.1(2)).
  The algebraic number theory (lifting congruence, Frobenius identity, unramified
  Dedekind intersection, Galois-embedding invariance, Hadamard's inequality over C) is
  proved in `paper.tex`, and the finite content computations on M_p in {6, 30, 210, 2310}
  are done by `prove_4x4_all_sqfree.cpp` (cross-checked by `audit_all.py` and
  `crosscheck_content_spectra.py`).
-/

/-- A positive natural number is square-free if no square d^2 (d > 1) divides it. -/
def IsSquarefree (m : Nat) : Prop :=
  m ≥ 1 ∧ ∀ d : Nat, d > 1 → ¬ (d * d ∣ m)

/-- Elementary primality predicate over Nat. -/
def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-! ## 1. Fiber-Flag Partition Bounds (Lemma 2.2(i) & Theorem 5.1(1)) -/

/--
  Lemma 2.2(i) (Partition Bound for |I| <= 5):
  For any nested flag of fiber level sizes t0 >= t1 >= 0 with t0 + t1 + r_rest <= 5,
  every higher fiber level (t1 and beyond) has size at most 2.
-/
theorem partition_bound_le_5 (t0 t1 r_rest : Nat)
    (h_mono : t1 ≤ t0) (h_sum : t0 + t1 + r_rest ≤ 5) : t1 ≤ 2 := by
  omega

/-- Corollary 1a (4x4 Fiber Flag Structure): t0 >= t1 >= t2 >= t3 summing to 4. -/
theorem partition_bound_4x4 (t0 t1 t2 t3 : Nat)
    (h1 : t1 ≤ t0) (h2 : t2 ≤ t1) (h3 : t3 ≤ t2)
    (h_sum : t0 + t1 + t2 + t3 = 4) :
    t1 ≤ 2 ∧ (t0 ≥ 3 → t1 ≤ 1 ∧ t2 = 0 ∧ t3 = 0) := by
  omega

/-- Corollary 1b (5x5 Fiber Flag Structure): t0 >= t1 >= t2 >= t3 >= t4 summing to 5. -/
theorem partition_bound_5x5 (t0 t1 t2 t3 t4 : Nat)
    (h1 : t1 ≤ t0) (h2 : t2 ≤ t1) (h3 : t3 ≤ t2) (h4 : t4 ≤ t3)
    (h_sum : t0 + t1 + t2 + t3 + t4 = 5) :
    t1 ≤ 2 ∧ t2 ≤ 1 ∧ t3 ≤ 1 ∧ t4 ≤ 1 := by
  omega

/--
  Theorem 5.1(1) (Universal 5x5 Fiber-Collision Reduction):
  If a 5-element subset I has a fiber collision modulo m (t1 >= 1),
  then the top fiber T_0 = I mod m has size t0 <= 4.
-/
theorem fiber_collision_5x5_reduces_to_4x4 (t0 t1 r_rest : Nat)
    (h_sum : t0 + t1 + r_rest = 5) (h_collision : t1 ≥ 1) : t0 ≤ 4 := by
  omega

/-! ## 2. Square-Free Unit-Fiber Core (Lemma 2.2(ii)) -/

/--
  Exact 2x2 DFT exponent factorization identity:
  For a <= b, a^2 + b^2 = 2ab + (b - a)^2, backing
  det F_m(omega)[{a,b},{a,b}] = omega^{2ab} * (omega^{(b-a)^2} - 1).
-/
theorem dft_2x2_exponent_identity (a b : Nat) (hab : a ≤ b) :
    a * a + b * b = 2 * a * b + (b - a) * (b - a) := by
  have hb : b = a + (b - a) := by omega
  have h1 : b * b = (a + (b - a)) * (a + (b - a)) := by rw [← hb]
  have h2 : (a + (b - a)) * (a + (b - a)) = a * a + a * (b - a) + ((b - a) * a + (b - a) * (b - a)) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have h3 : 2 * a * b = 2 * a * (a + (b - a)) := by rw [← hb]
  have h4 : 2 * a * (a + (b - a)) = 2 * a * a + 2 * a * (b - a) := Nat.mul_add (2 * a) a (b - a)
  have h5 : (b - a) * a = a * (b - a) := Nat.mul_comm (b - a) a
  have h6 : 2 * a * a = a * a + a * a := by
    rw [Nat.two_mul, Nat.add_mul]
  have h7 : 2 * a * (b - a) = a * (b - a) + a * (b - a) := by
    rw [Nat.two_mul, Nat.add_mul]
  omega

/--
  Square-Free Non-Divisibility Theorem (core number-theoretic engine of Lemma 2.2(ii)):
  If m is square-free and m | x^2, then m | x.
-/
theorem sqfree_dvd_of_dvd_sq (m x : Nat) (hm : IsSquarefree m) (h : m ∣ x * x) : m ∣ x := by
  let g := Nat.gcd m x
  have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left x hm.1
  have hgm : g ∣ m := Nat.gcd_dvd_left m x
  have hgx : g ∣ x := Nat.gcd_dvd_right m x
  let q := m / g
  let y := x / g
  have hmq : g * q = m := Nat.mul_div_cancel' hgm
  have hxy : g * y = x := Nat.mul_div_cancel' hgx
  have hcop : Nat.Coprime q y := Nat.coprime_div_gcd_div_gcd hg_pos
  have hq_pos : q ≥ 1 := by
    by_cases hq0 : q = 0
    · rw [hq0, Nat.mul_zero] at hmq
      have := hm.1
      omega
    · exact Nat.pos_of_ne_zero hq0
  by_cases hq1 : q = 1
  · rw [hq1, Nat.mul_one] at hmq
    rw [← hmq]
    exact hgx
  · have hq_gt1 : q > 1 := by omega
    have h_dvd1 : g * q ∣ g * (g * (y * y)) := by
      rw [hmq]
      have hxx : x * x = g * (g * (y * y)) := by
        rw [← hxy]
        have ha : (g * y) * (g * y) = g * (y * (g * y)) := Nat.mul_assoc g y (g * y)
        rw [ha]
        have hb : y * (g * y) = g * (y * y) := by
          rw [← Nat.mul_assoc, Nat.mul_comm y g, Nat.mul_assoc]
        rw [hb]
      rw [← hxx]
      exact h
    have h_dvd2 : q ∣ g * (y * y) := (Nat.mul_dvd_mul_iff_left hg_pos).mp h_dvd1
    have hcop2 : Nat.Coprime q (y * y) := hcop.mul_right hcop
    have hqg : q ∣ g := hcop2.dvd_of_dvd_mul_right h_dvd2
    have hqq_m : q * q ∣ m := by
      rw [← hmq]
      exact Nat.mul_dvd_mul_right hqg q
    exact False.elim (hm.2 q hq_gt1 hqq_m)

/--
  Direct Corollary for Lemma 2.2(ii):
  For any square-free m and 0 <= a < b < m, m does not divide (b - a)^2.
  Hence omega_p^{(b-a)^2} != 1 at EVERY prime ideal p_ideal | p (p not| m).
-/
theorem sqfree_not_dvd_diff_sq (m a b : Nat) (hm : IsSquarefree m)
    (hab : a < b) (hbm : b < m) : ¬ (m ∣ (b - a) * (b - a)) := by
  intro hdvd
  have h1 : m ∣ b - a := sqfree_dvd_of_dvd_sq m (b - a) hm hdvd
  have hle : m ≤ b - a := Nat.le_of_dvd (by omega) h1
  omega

/-! ## 3. Normal-Basis Mobius Coordinate Disjointness (Theorem 3.1(1)) -/

/--
  Coprime-Factor Disjointness for Normal-Basis Mobius Coordinates:
  For j coprime to m (j <= m) and any d | m, d cannot divide both e and (e + m - j)
  unless d = 1. Thus in m | e(e - j), the prime factors of m partition disjointly into
  {q | e} and {q | (e - j)}.
-/
theorem mobius_factors_disjoint (m e j d : Nat)
    (hcop : Nat.Coprime j m) (hdm : d ∣ m) (hde : d ∣ e)
    (hdej : d ∣ e + m - j) (hj : j ≤ m) : d = 1 := by
  have hdem : d ∣ e + m := Nat.dvd_add hde hdm
  have hdj : d ∣ j := by
    have hsub : e + m - (e + m - j) = j := by omega
    rw [← hsub]
    exact Nat.dvd_sub hdem hdej
  have hd1 : d ∣ Nat.gcd j m := Nat.dvd_gcd hdj hdm
  rw [hcop.gcd_eq_one] at hd1
  exact Nat.eq_one_of_dvd_one hd1

/-! ## 4. Hadamard Prime Thresholds & Prime Exhaustion (Theorem 3.1(3) & Theorem 4.2) -/

theorem hadamard_threshold_3x3 (p : Nat) (hp : p ≥ 7) : p * p > 3 ^ 3 := by
  have h1 : 7 * 7 ≤ p * p := Nat.mul_le_mul hp hp
  omega

theorem hadamard_threshold_4x4 (p : Nat) (hp : p ≥ 17) : p * p > 4 ^ 4 := by
  have h1 : 17 * 17 ≤ p * p := Nat.mul_le_mul hp hp
  omega

theorem hadamard_threshold_5x5 (p : Nat) (hp : p ≥ 59) : p * p > 5 ^ 5 := by
  have h1 : 59 * 59 ≤ p * p := Nat.mul_le_mul hp hp
  omega

/--
  Exact Prime Exhaustion for Theorem 4.2:
  Every prime p satisfying the 4x4 Hadamard bound p^2 <= 4^4 = 256
  belongs to {2, 3, 5, 7, 11, 13}. Since the largest prime factor of any
  composite square-free N > 6 is at least 5, only p in {5, 7, 11, 13} remain.
-/
theorem hadamard_4x4_primes_le_16 (p : Nat) (hp : IsPrime p) (hbound : p * p ≤ 4 ^ 4) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := by
  have hle16 : p ≤ 16 := by
    by_cases hle : p ≤ 16
    · exact hle
    · have h17 : p ≥ 17 := by omega
      have h2 : p * p > 4 ^ 4 := hadamard_threshold_4x4 p h17
      omega
  have hge2 : p ≥ 2 := hp.1
  have h4  : p ≠ 4  := fun h => by subst h; have := hp.2 2 ⟨2, rfl⟩; omega
  have h6  : p ≠ 6  := fun h => by subst h; have := hp.2 2 ⟨3, rfl⟩; omega
  have h8  : p ≠ 8  := fun h => by subst h; have := hp.2 2 ⟨4, rfl⟩; omega
  have h9  : p ≠ 9  := fun h => by subst h; have := hp.2 3 ⟨3, rfl⟩; omega
  have h10 : p ≠ 10 := fun h => by subst h; have := hp.2 2 ⟨5, rfl⟩; omega
  have h12 : p ≠ 12 := fun h => by subst h; have := hp.2 2 ⟨6, rfl⟩; omega
  have h14 : p ≠ 14 := fun h => by subst h; have := hp.2 2 ⟨7, rfl⟩; omega
  have h15 : p ≠ 15 := fun h => by subst h; have := hp.2 3 ⟨5, rfl⟩; omega
  have h16 : p ≠ 16 := fun h => by subst h; have := hp.2 2 ⟨8, rfl⟩; omega
  omega

/-! ## 5. Even Square-Free Antipodal Block-Factorization Lemmas (Theorem 5.1(2)) -/

/--
  Dimension bound for Theorem 5.1(2):
  Whenever r + s <= 4, both block factors A U B (size r + s) and A (size r)
  have size <= 4 (covering orders 2r + s up to 8).
-/
theorem antipodal_block_sizes_le_4 (r s : Nat) (hrs : r + s ≤ 4) :
    r ≤ 4 ∧ r + s ≤ 4 ∧ 2 * r + s ≤ 8 := by
  omega

/--
  Parity-sign flip for odd m in Theorem 5.1(2):
  For odd m = 2k + 1, (-1)^(a + m) = -((-1)^a) in Int, giving exact signed
  block elimination for both even-parity and odd-parity sets B.
-/
theorem odd_shift_sign_flip (a k : Nat) :
    (-1 : Int) ^ (a + (2 * k + 1)) = -((-1 : Int) ^ a) := by
  rw [Int.pow_add, Int.pow_succ, Int.pow_mul]
  have hsq : (-1 : Int) ^ 2 = 1 := by decide
  rw [hsq, Int.one_pow]
  omega

/-! ## 6. Exact Orbit-Sum Completeness Identity for m = 33 (Theorem 6.1(2)) -/

theorem orbit_sum_m33_identity :
    (2 ^ 33 - 2 - 2 * 33) / 2 = 4294967262 := by
  decide
