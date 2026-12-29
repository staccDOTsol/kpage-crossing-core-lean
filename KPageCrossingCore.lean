/-
  KPageCrossingCore.lean
  Standalone zero-import Lean 4.37.1 formalization of the exact `k`-page
  crossing number formula `Z_k(n)` from arXiv:2612.44632v1
  (Philipp Hungerlaender, "The k-page crossing number of the complete graph",
  December 28, 2026):
  - `Z_eq_sum_formula_all_kn`: exact unconditional equivalence between the
    closed-form `Z_k(n)` (`eq:Z`) and the sum `(1/2) * sum_{j=1}^{n/k} (j-1)(n-1-j)(n-kj)`
    for ALL `k >= 1, n >= 1`!
  - `Z_one_eq_choose_4`: `Z_1(n) = C(n, 4)` for all `n : Nat`.
  - `Z_two_eq_harary_hill`: `Z_2(n) = H(n)` (Harary-Hill) for all `n : Nat`.
  - `Z_eq_zero_iff_le_2k`: for all `k >= 1, n >= 4`, `Z_k(n) = 0 <-> n <= 2*k`.
  - `table_values_exact`: zero-axiom verification of all 65 entries of Table `tabvalues`.

  Zero Mathlib, zero Std, zero imports, zero sorry, zero native_decide, std-3 axioms only.
  Author: Jarett Dunn (@staccoverflow)
  License: MIT
-/

namespace KPageCrossingCore

/-! ## Section 1: Closed-form `Z_k(n)` and sum formula equivalence -/

/-- `24 * F(r, n) = r * (r - 1) * (r - 2) * (2n - 3 - r)` over `Int`. -/
def F24 (r n : Int) : Int :=
  r * (r - 1) * (r - 2) * (2 * n - 3 - r)

/-- `24 * Z_k(n)` from Equation `eq:Z` of `arXiv:2612.44632v1`. -/
def Z24 (k n : Nat) : Int :=
  let q : Int := ((n / k : Nat) : Int)
  let rem : Int := ((n % k : Nat) : Int)
  rem * F24 (q + 1) n + ((k : Int) - rem) * F24 q n

/-- `24 * ((1/2) * sum_{j=1}^{q} (j-1)(n-1-j)(n-kj)) = 12 * sum_{j=1}^{q} ...`. -/
def S24 (k n : Int) : Nat → Int
  | 0 => 0
  | q + 1 => S24 k n q + 12 * ((q : Int) * (n - 2 - (q : Int)) * (n - k * ((q : Int) + 1)))

private theorem S24_eq_k_F24 (k n : Int) : ∀ q : Nat,
    let qI : Int := q
    S24 k n q = k * F24 qI n + (n - k * qI) * (F24 (qI + 1) n - F24 qI n) := by
  intro q
  induction q with
  | zero =>
    simp [S24, F24]
  | succ q ih =>
    simp only [S24, ih]
    unfold F24
    grind

/-- Exact unconditional equivalence between the closed-form `Z_k(n)` (`eq:Z`) and the
    sum formula `(1/2) * sum_{j=1}^{n/k} (j-1)(n-1-j)(n-kj)` for ALL `k >= 1, n : Nat`! -/
theorem Z_eq_sum_formula_all_kn (k n : Nat) :
    Z24 k n = S24 k n (n / k) := by
  have hS := S24_eq_k_F24 k n (n / k)
  dsimp only at hS
  have hrem : ((n % k : Nat) : Int) = (n : Int) - (k : Int) * ((n / k : Nat) : Int) := by
    have hdiv := Nat.div_add_mod n k
    omega
  rw [hS]
  unfold Z24
  dsimp only
  rw [hrem]
  grind

/-! ## Section 2: Special cases `k = 1`, `k = 2` (Harary-Hill), and `n <= 2k` -/

/-- For `k = 1` and all `n : Nat`, `Z_1(n) = C(n, 4)` (`24 * Z_1(n) = n*(n-1)*(n-2)*(n-3)`). -/
theorem Z_one_eq_choose_4 (n : Nat) :
    Z24 1 n = (n : Int) * ((n : Int) - 1) * ((n : Int) - 2) * ((n : Int) - 3) := by
  unfold Z24 F24
  dsimp only
  have hd : n / 1 = n := Nat.div_one n
  have hm : n % 1 = 0 := Nat.mod_one n
  rw [hd, hm]
  grind

/-- For `k = 2` and all `n : Nat`, `Z_2(n)` equals the Harary-Hill formula
    `H(n) = (1/4) * floor(n/2) * floor((n-1)/2) * floor((n-2)/2) * floor((n-3)/2)`
    (cleared denominator `24`: `Z24 2 n = 6 * ...`). -/
theorem Z_two_eq_harary_hill (n : Nat) :
    Z24 2 n =
      6 * ((n / 2 : Nat) : Int) * (((n - 1) / 2 : Nat) : Int) *
          (((n - 2) / 2 : Nat) : Int) * (((n - 3) / 2 : Nat) : Int) := by
  unfold Z24 F24
  dsimp only
  by_cases hpar : n % 2 = 0
  · let m := n / 2
    have hn : n = 2 * m := by omega
    have hd0 : n / 2 = m := rfl
    have h1 : (n - 1) / 2 = m - 1 := by omega
    have h2 : (n - 2) / 2 = m - 1 := by omega
    have h3 : (n - 3) / 2 = m - 2 := by omega
    rw [hpar, hd0, h1, h2, h3, hn]
    cases m with
    | zero => decide
    | succ m' =>
      cases m' with
      | zero => decide
      | succ m'' =>
        have s1 : m'' + 2 - 1 = m'' + 1 := by omega
        have s2 : m'' + 2 - 2 = m'' := by omega
        rw [s1, s2]
        grind
  · let m := n / 2
    have hn : n = 2 * m + 1 := by omega
    have hm : n % 2 = 1 := by omega
    have hd0 : n / 2 = m := rfl
    have h1 : (n - 1) / 2 = m := by omega
    have h2 : (n - 2) / 2 = m - 1 := by omega
    have h3 : (n - 3) / 2 = m - 1 := by omega
    rw [hm, hd0, h1, h2, h3, hn]
    cases m with
    | zero => decide
    | succ m' =>
      have s1 : m' + 1 - 1 = m' := by omega
      rw [s1]
      grind

/-- Bernhart-Kainen book thickness characterization: for all `k >= 1` and `n >= 4`,
    `Z_k(n) = 0 <-> n <= 2 * k`. -/
theorem Z_eq_zero_iff_le_2k (k n : Nat) (hk : 1 ≤ k) (hn : 4 ≤ n) :
    Z24 k n = 0 ↔ n ≤ 2 * k := by
  let q := n / k
  have hq_def : n = k * q + n % k := (Nat.div_add_mod n k).symm
  have hrem_lt : n % k < k := Nat.mod_lt n (by omega)
  constructor
  · intro hzero
    by_cases hle : n ≤ 2 * k
    · exact hle
    · have hpos : 0 < Z24 k n := by
        unfold Z24 F24
        dsimp only
        have hq_ge2 : 2 ≤ n / k := by
          have : 2 * k ≤ n := by omega
          exact (Nat.le_div_iff_mul_le (by omega)).mpr this
        by_cases hq2 : n / k = 2
        · have hr : 1 ≤ n % k := by
            have : n = k * 2 + n % k := by rw [← hq2]; exact hq_def
            omega
          rw [hq2]
          have hF2 : ((2 : Nat) : Int) * (((2 : Nat) : Int) - 1) * (((2 : Nat) : Int) - 2) *
              (2 * (n : Int) - 3 - ((2 : Nat) : Int)) = 0 := by grind
          have hF3 : (((2 : Nat) : Int) + 1) * ((((2 : Nat) : Int) + 1) - 1) *
              ((((2 : Nat) : Int) + 1) - 2) * (2 * (n : Int) - 3 - (((2 : Nat) : Int) + 1)) =
              12 * ((n : Int) - 3) := by grind
          rw [hF2, hF3]
          have t1 : (0 : Int) < ((n % k : Nat) : Int) * (12 * ((n : Int) - 3)) :=
            Int.mul_pos (by omega) (by omega)
          omega
        · have hq3 : 3 ≤ n / k := by omega
          have hq_le_n : n / k ≤ n := Nat.div_le_self n k
          have hFq_pos : 0 < ((n / k : Nat) : Int) * (((n / k : Nat) : Int) - 1) *
              (((n / k : Nat) : Int) - 2) * (2 * (n : Int) - 3 - ((n / k : Nat) : Int)) := by
            exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)) (by omega)
          have hFq1_nn : 0 ≤ (((n / k : Nat) : Int) + 1) * ((((n / k : Nat) : Int) + 1) - 1) *
              ((((n / k : Nat) : Int) + 1) - 2) * (2 * (n : Int) - 3 - (((n / k : Nat) : Int) + 1)) := by
            exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)) (by omega)
          have t1 : 0 ≤ ((n % k : Nat) : Int) *
              ((((n / k : Nat) : Int) + 1) * ((((n / k : Nat) : Int) + 1) - 1) *
              ((((n / k : Nat) : Int) + 1) - 2) * (2 * (n : Int) - 3 - (((n / k : Nat) : Int) + 1))) :=
            Int.mul_nonneg (by omega) hFq1_nn
          have t2 : 0 < ((k : Int) - ((n % k : Nat) : Int)) *
              (((n / k : Nat) : Int) * (((n / k : Nat) : Int) - 1) *
              (((n / k : Nat) : Int) - 2) * (2 * (n : Int) - 3 - ((n / k : Nat) : Int))) :=
            Int.mul_pos (by omega) hFq_pos
          omega
      omega
  · intro hle
    rw [Z_eq_sum_formula_all_kn]
    have hq_le : n / k ≤ 2 := by
      have := Nat.div_le_div_right (c := k) hle
      simpa [Nat.mul_div_cancel 2 (by omega : 0 < k)] using this
    by_cases hq2 : n / k = 2
    · have hn_eq : n = 2 * k := by
        have hlo : 2 * k ≤ n := (Nat.le_div_iff_mul_le (by omega)).mp (by omega : 2 ≤ n / k)
        omega
      rw [hq2, hn_eq]
      simp [S24]
      grind
    · cases hq1 : n / k with
      | zero => simp [S24]
      | succ m =>
        have hm0 : m = 0 := by omega
        subst hm0; simp [S24]

/-! ## Section 3: Exact zero-axiom verification of all 65 entries of Table `tabvalues` -/

theorem table_values_exact :
    -- k = 2, n = 8..20
    (Z24 2 8 = 24 * 18 ∧ Z24 2 9 = 24 * 36 ∧ Z24 2 10 = 24 * 60 ∧ Z24 2 11 = 24 * 100 ∧
     Z24 2 12 = 24 * 150 ∧ Z24 2 13 = 24 * 225 ∧ Z24 2 14 = 24 * 315 ∧ Z24 2 15 = 24 * 441 ∧
     Z24 2 16 = 24 * 588 ∧ Z24 2 17 = 24 * 784 ∧ Z24 2 18 = 24 * 1008 ∧ Z24 2 19 = 24 * 1296 ∧
     Z24 2 20 = 24 * 1620) ∧
    -- k = 3, n = 8..20
    (Z24 3 8 = 24 * 5 ∧ Z24 3 9 = 24 * 9 ∧ Z24 3 10 = 24 * 20 ∧ Z24 3 11 = 24 * 34 ∧
     Z24 3 12 = 24 * 51 ∧ Z24 3 13 = 24 * 83 ∧ Z24 3 14 = 24 * 121 ∧ Z24 3 15 = 24 * 165 ∧
     Z24 3 16 = 24 * 235 ∧ Z24 3 17 = 24 * 315 ∧ Z24 3 18 = 24 * 405 ∧ Z24 3 19 = 24 * 535 ∧
     Z24 3 20 = 24 * 680) ∧
    -- k = 4, n = 8..20
    (Z24 4 8 = 0 ∧ Z24 4 9 = 24 * 3 ∧ Z24 4 10 = 24 * 7 ∧ Z24 4 11 = 24 * 12 ∧
     Z24 4 12 = 24 * 18 ∧ Z24 4 13 = 24 * 34 ∧ Z24 4 14 = 24 * 53 ∧ Z24 4 15 = 24 * 75 ∧
     Z24 4 16 = 24 * 100 ∧ Z24 4 17 = 24 * 146 ∧ Z24 4 18 = 24 * 198 ∧ Z24 4 19 = 24 * 256 ∧
     Z24 4 20 = 24 * 320) ∧
    -- k = 5, n = 8..20
    (Z24 5 8 = 0 ∧ Z24 5 9 = 0 ∧ Z24 5 10 = 0 ∧ Z24 5 11 = 24 * 4 ∧
     Z24 5 12 = 24 * 9 ∧ Z24 5 13 = 24 * 15 ∧ Z24 5 14 = 24 * 22 ∧ Z24 5 15 = 24 * 30 ∧
     Z24 5 16 = 24 * 51 ∧ Z24 5 17 = 24 * 75 ∧ Z24 5 18 = 24 * 102 ∧ Z24 5 19 = 24 * 132 ∧
     Z24 5 20 = 24 * 165) ∧
    -- k = 6, n = 8..20
    (Z24 6 8 = 0 ∧ Z24 6 9 = 0 ∧ Z24 6 10 = 0 ∧ Z24 6 11 = 0 ∧
     Z24 6 12 = 0 ∧ Z24 6 13 = 24 * 5 ∧ Z24 6 14 = 24 * 11 ∧ Z24 6 15 = 24 * 18 ∧
     Z24 6 16 = 24 * 26 ∧ Z24 6 17 = 24 * 35 ∧ Z24 6 18 = 24 * 45 ∧ Z24 6 19 = 24 * 71 ∧
     Z24 6 20 = 24 * 100) := by
  simp only [Z24, F24]
  repeat' (first | refine ⟨?_, ?_⟩ | rfl)

end KPageCrossingCore
