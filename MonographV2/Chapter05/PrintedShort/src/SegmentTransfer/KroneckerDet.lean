import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# 2-Level Kronecker Matrix Verification & Block-Schur Determinant Lemma

Provides `--trust=0`, zero-`native_decide` kernel verification of matrix identities
`A * B = C` over `ZMod 1009` via base-`2^32` Kronecker substitution (GMP `Nat.mul`),
plus a block-diagonal + Schur-complement right-inverse lemma proving `det ≠ 0`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker

open Polynomial Matrix

private lemma eval_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℕ[X]) (a : ℕ) :
    (∑ i ∈ s, f i).eval a = ∑ i ∈ s, (f i).eval a :=
  map_sum (evalRingHom a) f s

private lemma finset_sum_coeff' {ι : Type*} (s : Finset ι) (f : ι → ℕ[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- Packing radix `2^32`. For any inner dimension `m ≤ 256` and entries `< 1009`,
every dot product satisfies `m * 1008 * 1008 < 2^32`, guaranteeing zero carry. -/
def B32 : ℕ := 4294967296

lemma B32_eq : B32 = 2 ^ 32 := by decide

lemma B32_pos : 0 < B32 := by decide

/-- Extract the `j`-th 32-bit lane of a packed natural number `x`. -/
def lane (x j : ℕ) : ℕ := (x >>> (32 * j)) % B32

lemma shiftRight_eq_div_B32 (x j : ℕ) : x >>> (32 * j) = x / B32 ^ j := by
  rw [Nat.shiftRight_eq_div_pow, B32_eq, ← pow_mul]

lemma lane_eq_div_mod (x j : ℕ) : lane x j = (x / B32 ^ j) % B32 := by
  rw [lane, shiftRight_eq_div_B32]

lemma lane_zero (j : ℕ) : lane 0 j = 0 := by
  simp [lane_eq_div_mod]

lemma lane_shiftRight_32 (x j : ℕ) : lane (x >>> 32) j = lane x (j + 1) := by
  rw [lane_eq_div_mod, lane_eq_div_mod, Nat.shiftRight_eq_div_pow, ← B32_eq,
      Nat.div_div_eq_div_mul, pow_succ']

/-- Check that `x` has all lanes `< 1009` for indices `< m` and is `0` above lane `m`. -/
def lanesLt (x : ℕ) : ℕ → Bool
  | 0 => x == 0
  | k + 1 => decide (x % B32 < 1009) && lanesLt (x >>> 32) k

lemma lanesLt_spec : ∀ (m x : ℕ), lanesLt x m = true →
    (∀ j, j < m → lane x j < 1009) ∧
    (∀ j, m ≤ j → lane x j = 0) ∧
    x = (∑ j ∈ Finset.range m, C (lane x j) * X ^ j).eval B32
  | 0, x, hx => by
    simp only [lanesLt, beq_iff_eq] at hx
    subst hx
    refine ⟨fun _ hj => by omega, fun j _ => lane_zero j, by simp⟩
  | k + 1, x, hx => by
    simp only [lanesLt, Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨h0, hrest⟩ := hx
    have ih := lanesLt_spec k (x >>> 32) hrest
    refine ⟨?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [lane_eq_div_mod] using h0
      | succ j' =>
        rw [← lane_shiftRight_32]
        exact ih.1 j' (by omega)
    · intro j hj
      cases j with
      | zero => omega
      | succ j' =>
        rw [← lane_shiftRight_32]
        exact ih.2.1 j' (by omega)
    · rw [Finset.sum_range_succ', eval_add, eval_finset_sum']
      simp only [eval_mul, eval_C, eval_pow, eval_X, pow_zero, mul_one,
        pow_succ, ← mul_assoc, ← Finset.sum_mul]
      have hsum : ∑ i ∈ Finset.range k, lane x (i + 1) * B32 ^ i =
          (∑ j ∈ Finset.range k, C (lane (x >>> 32) j) * X ^ j).eval B32 := by
        rw [eval_finset_sum']
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [lane_shiftRight_32]
      rw [hsum, ← ih.2.2, Nat.shiftRight_eq_div_pow, ← B32_eq]
      simp only [lane_eq_div_mod, pow_zero, Nat.div_one]
      have hdiv := Nat.div_add_mod x B32
      rw [Nat.mul_comm] at hdiv
      omega

/-- Fundamental base-`B32` digit extraction lemma: if every coefficient of `P : ℕ[X]`
is strictly less than `B32`, then `(P.eval B32 / B32^k) % B32 = P.coeff k`. -/
lemma eval_bound_of_natDegree_lt {P : ℕ[X]} {n : ℕ}
    (hdeg : ∀ i, n ≤ i → P.coeff i = 0)
    (hcoeff : ∀ i, P.coeff i < B32) :
    P.eval B32 < B32 ^ n := by
  induction n generalizing P with
  | zero =>
    have hP : P = 0 := by
      ext i
      exact hdeg i (Nat.zero_le i)
    simp [hP]
  | succ k ih =>
    let Q : ℕ[X] := ∑ j ∈ Finset.range k, C (P.coeff (j + 1)) * X ^ j
    have hQ_coeff : ∀ j, Q.coeff j = P.coeff (j + 1) := by
      intro j
      simp only [Q, finset_sum_coeff', coeff_C_mul_X_pow]
      by_cases hj : j < k
      · rw [Finset.sum_ite_eq]; simp [hj]
      · rw [Finset.sum_ite_eq]; simp [hj, hdeg (j + 1) (by omega)]
    have hsplit : P = C (P.coeff 0) + X * Q := by
      ext i
      cases i with
      | zero => simp
      | succ j => simp [hQ_coeff]
    have h1 := ih (fun i hi => by rw [hQ_coeff]; exact hdeg (i + 1) (by omega))
      (fun i => by rw [hQ_coeff]; exact hcoeff (i + 1))
    have h0 := hcoeff 0
    conv_lhs => rw [hsplit]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    have hstep : P.coeff 0 + B32 * Q.eval B32 < B32 + B32 * (B32 ^ k - 1) := by
      have : Q.eval B32 ≤ B32 ^ k - 1 := Nat.le_sub_one_of_lt h1
      have : B32 * Q.eval B32 ≤ B32 * (B32 ^ k - 1) := Nat.mul_le_mul_left B32 this
      omega
    have hpos : 1 ≤ B32 ^ k := Nat.one_le_pow k B32 B32_pos
    calc P.coeff 0 + B32 * Q.eval B32
        < B32 + B32 * (B32 ^ k - 1) := hstep
      _ = B32 * (1 + (B32 ^ k - 1)) := by ring
      _ = B32 * B32 ^ k := by rw [Nat.add_sub_of_le hpos]
      _ = B32 ^ (k + 1) := by rw [pow_succ']

lemma eval_div_mod_eq_coeff (P : ℕ[X]) (hP : ∀ i, P.coeff i < B32) (k : ℕ) :
    lane (P.eval B32) k = P.coeff k := by
  rw [lane_eq_div_mod]
  let P_lo : ℕ[X] := ∑ i ∈ Finset.range k, C (P.coeff i) * X ^ i
  let P_hi : ℕ[X] := ∑ i ∈ Finset.range (P.natDegree + 1 - (k + 1)),
    C (P.coeff (i + k + 1)) * X ^ i
  have hP_eq : P = P_lo + C (P.coeff k) * X ^ k + X ^ (k + 1) * P_hi := by
    ext i
    simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow_mul', P_lo, P_hi, finset_sum_coeff']
    by_cases hik : i < k
    · have h1 : (∑ x ∈ Finset.range k, if i = x then P.coeff x else 0) = P.coeff i := by
        rw [Finset.sum_ite_eq]; simp [hik]
      have h2 : ¬ (i = k) := by omega
      have h3 : ¬ (k + 1 ≤ i) := by omega
      simp [h1, h2, h3]
    · by_cases heq : i = k
      · subst heq
        have h1 : (∑ x ∈ Finset.range i, if i = x then P.coeff x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          simp [show i ≠ x by have := Finset.mem_range.mp hx; omega]
        have h3 : ¬ (i + 1 ≤ i) := by omega
        simp [h1, h3]
      · have hgt : k + 1 ≤ i := by omega
        have h1 : (∑ x ∈ Finset.range k, if i = x then P.coeff x else 0) = 0 := by
          apply Finset.sum_eq_zero; intro x hx
          simp [show i ≠ x by have := Finset.mem_range.mp hx; omega]
        simp only [h1, heq, ↓reduceIte, hgt, zero_add, add_zero]
        by_cases hle : i ≤ P.natDegree
        · have hmem : i - (k + 1) ∈ Finset.range (P.natDegree + 1 - (k + 1)) := by
            rw [Finset.mem_range]; omega
          rw [Finset.sum_ite_eq]; simp only [hmem, ↓reduceIte]
          congr 1; omega
        · have hzero : P.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hzero]
          symm
          apply Finset.sum_eq_zero; intro x hx
          have hx' := Finset.mem_range.mp hx
          have : i - (k + 1) ≠ x := by omega
          simp [this]
  have hlo_lt : P_lo.eval B32 < B32 ^ k := by
    apply eval_bound_of_natDegree_lt
    · intro i hi
      simp only [P_lo, finset_sum_coeff', coeff_C_mul_X_pow]
      apply Finset.sum_eq_zero; intro x hx
      have := Finset.mem_range.mp hx
      simp [show i ≠ x by omega]
    · intro i
      simp only [P_lo, finset_sum_coeff', coeff_C_mul_X_pow]
      by_cases hi : i < k
      · rw [Finset.sum_ite_eq]; simp [hi, hP i]
      · rw [Finset.sum_ite_eq]; simp [hi, B32_pos]
  have hPowPos : 0 < B32 ^ k := pow_pos B32_pos k
  conv_lhs => rw [hP_eq]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have hrewrite :
      P_lo.eval B32 + P.coeff k * B32 ^ k + B32 ^ (k + 1) * P_hi.eval B32 =
      P_lo.eval B32 + (P.coeff k + B32 * P_hi.eval B32) * B32 ^ k := by
    rw [pow_succ']; ring
  rw [hrewrite, Nat.add_mul_div_right _ _ hPowPos, Nat.div_eq_of_lt hlo_lt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hP k)]

/-! ## Packed Chunked Matrix Multiplication -/

/-- Check that a chunk `cval` validly encodes `cnt` reversed columns of height `m`
spaced by `2 * m` lanes (lower `m` lanes `< 1009`, upper `m` padding lanes `0`). -/
def chunkValid (m : ℕ) (cval : ℕ) : ℕ → Bool
  | 0 => cval == 0
  | cnt + 1 =>
    lanesLt (cval % (B32 ^ (2 * m))) m &&
    chunkValid m (cval >>> (32 * (2 * m))) cnt

/-- Extract entry `(t, u)` from a packed chunk `cval` of reversed columns of height `m`:
column `u` occupies lanes `[u * 2m, u * 2m + m - 1]` in reverse order (`m - 1 - t`). -/
def chunkEntry (m cval u t : ℕ) : ℕ :=
  lane cval (u * (2 * m) + (m - 1 - t))

lemma chunkValid_spec (m : ℕ) : ∀ (cnt cval : ℕ), chunkValid m cval cnt = true →
    (∀ u < cnt, ∀ t < m, chunkEntry m cval u t < 1009) ∧
    (∀ i, (∀ u < cnt, ¬ (u * (2 * m) ≤ i ∧ i < u * (2 * m) + m)) → lane cval i = 0) ∧
    cval = (∑ u ∈ Finset.range cnt,
      X ^ (u * (2 * m)) * (∑ r ∈ Finset.range m, C (lane cval (u * (2 * m) + r)) * X ^ r)).eval B32
  | 0, cval, hc => by
    simp only [chunkValid, beq_iff_eq] at hc
    subst hc
    refine ⟨fun _ hu => by omega, fun i _ => lane_zero i, by simp⟩
  | cnt + 1, cval, hc => by
    simp only [chunkValid, Bool.and_eq_true] at hc
    obtain ⟨hlo, hhi⟩ := hc
    have hlo_spec := lanesLt_spec m (cval % B32 ^ (2 * m)) hlo
    have hhi_spec := chunkValid_spec m cnt (cval >>> (32 * (2 * m))) hhi
    have hlane_lo : ∀ j, j < 2 * m → lane (cval % B32 ^ (2 * m)) j = lane cval j := by
      intro j hj
      rw [lane_eq_div_mod, lane_eq_div_mod]
      have hpow : B32 ^ (2 * m) = B32 ^ j * B32 * B32 ^ (2 * m - 1 - j) := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have hpos : 0 < B32 ^ j := pow_pos B32_pos j
      have h1 := Nat.div_add_mod cval (B32 ^ (2 * m))
      set q := cval / B32 ^ (2 * m)
      set r := cval % B32 ^ (2 * m)
      have h2 : cval = r + (B32 * (B32 ^ (2 * m - 1 - j) * q)) * B32 ^ j := by
        calc cval = B32 ^ (2 * m) * q + r := h1.symm
          _ = B32 ^ j * B32 * B32 ^ (2 * m - 1 - j) * q + r := by rw [hpow]
          _ = r + (B32 * (B32 ^ (2 * m - 1 - j) * q)) * B32 ^ j := by ring
      conv_rhs => rw [h2]
      rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_left]
    have hlane_hi : ∀ j, lane (cval >>> (32 * (2 * m))) j = lane cval (j + 2 * m) := by
      intro j
      rw [lane_eq_div_mod, lane_eq_div_mod, shiftRight_eq_div_B32, Nat.div_div_eq_div_mul,
          ← pow_add, Nat.add_comm]
    refine ⟨?_, ?_, ?_⟩
    · intro u hu t ht
      cases u with
      | zero =>
        simp only [chunkEntry, zero_mul, zero_add]
        rw [← hlane_lo (m - 1 - t) (by omega)]
        exact hlo_spec.1 (m - 1 - t) (by omega)
      | succ u' =>
        simp only [chunkEntry]
        have hidx : (u' + 1) * (2 * m) + (m - 1 - t) = (u' * (2 * m) + (m - 1 - t)) + 2 * m := by ring
        rw [hidx, ← hlane_hi]
        exact hhi_spec.1 u' (by omega) t ht
    · intro i hi
      by_cases hlt : i < 2 * m
      · rw [← hlane_lo i hlt]
        have hge : m ≤ i := by
          by_contra h
          exact hi 0 (Nat.zero_lt_succ cnt) ⟨by simp, by omega⟩
        exact hlo_spec.2.1 i hge
      · have hge : 2 * m ≤ i := by omega
        have heq : i = (i - 2 * m) + 2 * m := by omega
        rw [heq, ← hlane_hi]
        apply hhi_spec.2.1
        intro u' hu' hrange
        apply hi (u' + 1) (by omega)
        have hmul : (u' + 1) * (2 * m) = u' * (2 * m) + 2 * m := by ring
        constructor <;> omega
    · rw [Finset.sum_range_succ', eval_add, eval_finset_sum']
      simp only [zero_mul, pow_zero, one_mul]
      have hfirst : (∑ r ∈ Finset.range m, C (lane cval (0 + r)) * X ^ r).eval B32 =
          cval % B32 ^ (2 * m) := by
        rw [hlo_spec.2.2]
        simp only [eval_finset_sum', eval_mul, eval_C, eval_pow, eval_X, zero_add]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hr' := Finset.mem_range.mp hr
        rw [hlane_lo r (by omega)]
      have hrest : (∑ x ∈ Finset.range cnt,
          (X ^ ((x + 1) * (2 * m)) *
            ∑ r ∈ Finset.range m, C (lane cval ((x + 1) * (2 * m) + r)) * X ^ r).eval B32) =
          B32 ^ (2 * m) * (cval >>> (32 * (2 * m))) := by
        rw [hhi_spec.2.2, eval_finset_sum', Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [eval_mul, eval_pow, eval_X, eval_finset_sum', eval_C]
        have hpow : B32 ^ ((x + 1) * (2 * m)) = B32 ^ (2 * m) * B32 ^ (x * (2 * m)) := by
          rw [← pow_add]; congr 1; ring
        rw [hpow, mul_assoc]
        congr 2
        refine Finset.sum_congr rfl fun r _ => ?_
        have hidx : (x + 1) * (2 * m) + r = (x * (2 * m) + r) + 2 * m := by ring
        rw [hidx, ← hlane_hi]
      rw [hfirst, hrest, shiftRight_eq_div_B32]
      have := Nat.div_add_mod cval (B32 ^ (2 * m))
      omega

/-- Core 2-level Kronecker dot-product theorem:
For `1 ≤ m ≤ 256`, a valid packed row `a` (`lanesLt a m = true`), and a valid chunk `cval`
of `cnt` reversed columns (`chunkValid m cval cnt = true`), the lane at offset
`u * (2 * m) + (m - 1)` of `a * cval` equals the exact integer dot product
`∑ t : Fin m, lane a t * chunkEntry m cval u t`. -/
theorem kronecker_dot_eq {m cnt a cval u : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 256)
    (ha : lanesLt a m = true) (hc : chunkValid m cval cnt = true)
    (hu : u < cnt) :
    lane (a * cval) (u * (2 * m) + (m - 1)) =
      ∑ t : Fin m, lane a t.val * chunkEntry m cval u t.val := by
  have ha_s := lanesLt_spec m a ha
  have hc_s := chunkValid_spec m cnt cval hc
  let P : ℕ[X] := ∑ j ∈ Finset.range m, C (lane a j) * X ^ j
  let Q : ℕ[X] := ∑ v ∈ Finset.range cnt,
    X ^ (v * (2 * m)) * (∑ r ∈ Finset.range m, C (lane cval (v * (2 * m) + r)) * X ^ r)
  have hP_eval : P.eval B32 = a := ha_s.2.2.symm
  have hQ_eval : Q.eval B32 = cval := hc_s.2.2.symm
  have hP_coeff : ∀ i, P.coeff i = if i < m then lane a i else 0 := by
    intro i; simp only [P, finset_sum_coeff', coeff_C_mul_X_pow]
    by_cases hi : i < m
    · rw [Finset.sum_ite_eq]; simp [hi]
    · rw [Finset.sum_ite_eq]; simp [hi]
  have hQ_coeff : ∀ i, Q.coeff i =
      if i / (2 * m) < cnt ∧ i % (2 * m) < m then lane cval i else 0 := by
    intro i
    simp only [Q, finset_sum_coeff', coeff_X_pow_mul']
    by_cases hcond : i / (2 * m) < cnt ∧ i % (2 * m) < m
    · simp only [hcond, and_self, ↓reduceIte]
      have hdiv_mem : i / (2 * m) ∈ Finset.range cnt := Finset.mem_range.mpr hcond.1
      rw [Finset.sum_eq_single (i / (2 * m))]
      · have hle : i / (2 * m) * (2 * m) ≤ i := Nat.div_mul_le_self i (2 * m)
        simp only [hle, ↓reduceIte, coeff_C_mul_X_pow]
        have hdm : i / (2 * m) * (2 * m) + i % (2 * m) = i := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod i (2 * m)
        have hrem : i - i / (2 * m) * (2 * m) = i % (2 * m) := by omega
        rw [hrem, Finset.sum_ite_eq]; simp only [Finset.mem_range.mpr hcond.2, ↓reduceIte]
        congr 1
      · intro v hv hne
        by_cases hle : v * (2 * m) ≤ i
        · simp only [hle, ↓reduceIte, coeff_C_mul_X_pow]
          apply Finset.sum_eq_zero; intro r hr
          have hr' := Finset.mem_range.mp hr
          have : i - v * (2 * m) ≠ r := by
            intro heq
            have h1 : i = v * (2 * m) + r := by omega
            have h2 : i / (2 * m) = v := by
              rw [h1, Nat.mul_comm v (2 * m), Nat.mul_add_div (by omega),
                  Nat.div_eq_of_lt (by omega), add_zero]
            exact hne h2.symm
          simp [this]
        · simp [hle]
      · intro hnot; exact absurd hdiv_mem hnot
    · simp only [hcond, ↓reduceIte]
      apply Finset.sum_eq_zero; intro v hv
      have hv' := Finset.mem_range.mp hv
      by_cases hle : v * (2 * m) ≤ i
      · simp only [hle, ↓reduceIte, coeff_C_mul_X_pow]
        apply Finset.sum_eq_zero; intro r hr
        have hr' := Finset.mem_range.mp hr
        have : i - v * (2 * m) ≠ r := by
          intro heq
          have h1 : i = v * (2 * m) + r := by omega
          have h2 : i / (2 * m) = v := by
            rw [h1, Nat.mul_comm v (2 * m), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (by omega), add_zero]
          have h3 : i % (2 * m) = r := by
            rw [h1, Nat.mul_comm v (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          exact hcond ⟨h2 ▸ hv', h3 ▸ hr'⟩
        simp [this]
      · simp [hle]
  have hPQ_lt : ∀ k, (P * Q).coeff k < B32 := by
    intro k
    rw [coeff_mul]
    have hle : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2) ≤
        ∑ _x ∈ Finset.range m, 1009 * 1009 := by
      have hsub : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2) =
          ∑ x ∈ (Finset.antidiagonal k).filter (fun p => p.1 < m), P.coeff x.1 * Q.coeff x.2 := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hmem hx
        simp only [Finset.mem_filter, not_and, not_lt] at hx
        have hge : m ≤ x.1 := hx hmem
        rw [hP_coeff]; simp [show ¬ x.1 < m by omega]
      rw [hsub]
      calc ∑ x ∈ (Finset.antidiagonal k).filter (fun p => p.1 < m), P.coeff x.1 * Q.coeff x.2
          ≤ ∑ _x ∈ (Finset.antidiagonal k).filter (fun p => p.1 < m), 1009 * 1009 := by
            apply Finset.sum_le_sum; intro x hx
            have hx1 : x.1 < m := (Finset.mem_filter.mp hx).2
            have h1 : P.coeff x.1 ≤ 1009 := by
              rw [hP_coeff]; simp only [hx1, ↓reduceIte]; exact Nat.le_of_lt (ha_s.1 x.1 hx1)
            have h2 : Q.coeff x.2 ≤ 1009 := by
              rw [hQ_coeff]
              split_ifs with h
              · have := hc_s.1 (x.2 / (2 * m)) h.1 (m - 1 - x.2 % (2 * m)) (by omega)
                simp only [chunkEntry] at this
                have hdm := Nat.div_add_mod x.2 (2 * m)
                have hsub2 : m - 1 - (m - 1 - x.2 % (2 * m)) = x.2 % (2 * m) := by omega
                rw [hsub2] at this
                have hidx : x.2 / (2 * m) * (2 * m) + x.2 % (2 * m) = x.2 := by
                  rw [Nat.mul_comm]; exact hdm
                rw [hidx] at this; exact Nat.le_of_lt this
              · omega
            exact Nat.mul_le_mul h1 h2
        _ = ((Finset.antidiagonal k).filter (fun p => p.1 < m)).card * (1009 * 1009) := by
            simp
        _ ≤ m * (1009 * 1009) := by
            apply Nat.mul_le_mul_right
            have hcard : ((Finset.antidiagonal k).filter (fun p => p.1 < m)).card ≤
                (Finset.range m).card := by
              apply Finset.card_le_card_of_injOn Prod.fst
              · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
              · intro x hx y hy hxy
                have hx' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
                have hy' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
                ext
                · exact hxy
                · omega
            simpa using hcard
        _ = ∑ _x ∈ Finset.range m, 1009 * 1009 := by simp
    have hbound : ∑ _x ∈ Finset.range m, 1009 * 1009 < B32 := by
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, B32]
      omega
    exact lt_of_le_of_lt hle hbound
  have hmain := eval_div_mod_eq_coeff (P * Q) hPQ_lt (u * (2 * m) + (m - 1))
  rw [eval_mul, hP_eval, hQ_eval] at hmain
  rw [hmain, coeff_mul]
  have hsub : ∑ x ∈ Finset.antidiagonal (u * (2 * m) + (m - 1)), P.coeff x.1 * Q.coeff x.2 =
      ∑ x ∈ (Finset.antidiagonal (u * (2 * m) + (m - 1))).filter (fun p => p.1 < m),
        P.coeff x.1 * Q.coeff x.2 := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hmem hx
    simp only [Finset.mem_filter, not_and, not_lt] at hx
    have hge : m ≤ x.1 := hx hmem
    rw [hP_coeff]; simp [show ¬ x.1 < m by omega]
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (t : Fin m) _ => (t.val, u * (2 * m) + (m - 1 - t.val))) ?_ ?_ ?_ ?_
  · intro t _
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    exact ⟨by omega, t.isLt⟩
  · intro t₁ _ t₂ _ h
    exact Fin.ext (congrArg Prod.fst h)
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hsum := Finset.mem_antidiagonal.mp hx'.1
    refine ⟨⟨x.1, hx'.2⟩, Finset.mem_univ _, ?_⟩
    ext
    · rfl
    · dsimp; omega
  · intro t _
    rw [hP_coeff]; simp only [t.isLt, ↓reduceIte]
    rw [hQ_coeff]
    have hdiv : (u * (2 * m) + (m - 1 - t.val)) / (2 * m) = u := by
      rw [Nat.mul_comm u (2 * m), Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
    have hmod : (u * (2 * m) + (m - 1 - t.val)) % (2 * m) = m - 1 - t.val := by
      rw [Nat.mul_comm u (2 * m), Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [hdiv, hmod]
    have hcond : u < cnt ∧ m - 1 - t.val < m := ⟨hu, by omega⟩
    simp only [hcond, and_self, ↓reduceIte]
    rfl

/-! ## Block-Diagonal + Schur Complement Invertibility Lemma -/

/-- If a matrix over a nontrivial commutative ring has a right inverse `A * B = 1`,
then `A.det ≠ 0`. -/
lemma det_ne_zero_of_mul_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [Nontrivial R] {A B : Matrix n n R}
    (h : A * B = 1) : A.det ≠ 0 := by
  intro h0
  have h1 : (A * B).det = (1 : Matrix n n R).det := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1
  exact zero_ne_one h1

/-- Block-Schur right-inverse lemma: if `A * Ainv = 1`, `A * X = B`, and
`(D - C * X) * Sinv = 1`, then `fromBlocks A B C D` has an explicit right inverse. -/
lemma fromBlocks_mul_right_inv {α β R : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]
    {A Ainv : Matrix α α R} {B X : Matrix α β R}
    {C : Matrix β α R} {D Sinv : Matrix β β R}
    (hA : A * Ainv = 1) (hX : A * X = B) (hS : (D - C * X) * Sinv = 1) :
    fromBlocks A B C D *
      fromBlocks (Ainv + X * Sinv * C * Ainv) (-(X * Sinv)) (-(Sinv * C * Ainv)) Sinv = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]
  congr 1
  · -- Top-left: A * (Ainv + X * Sinv * C * Ainv) + B * -(Sinv * C * Ainv) = 1
    rw [Matrix.mul_add, hA, Matrix.mul_neg]
    have h1 : A * (X * Sinv * C * Ainv) = B * (Sinv * C * Ainv) := by
      calc A * (X * Sinv * C * Ainv)
          = (A * X) * (Sinv * C * Ainv) := by simp only [Matrix.mul_assoc]
        _ = B * (Sinv * C * Ainv) := by rw [hX]
    rw [h1, add_neg_cancel_right]
  · -- Top-right: A * -(X * Sinv) + B * Sinv = 0
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, hX, neg_add_cancel]
  · -- Bottom-left: C * (Ainv + X * Sinv * C * Ainv) + D * -(Sinv * C * Ainv) = 0
    have h1 : C * (Ainv + X * Sinv * C * Ainv) + D * -(Sinv * C * Ainv) =
        (C - (D - C * X) * Sinv * C) * Ainv := by
      rw [Matrix.mul_add, Matrix.mul_neg, Matrix.sub_mul, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
      abel
    rw [h1, hS, Matrix.one_mul, sub_self, Matrix.zero_mul]
  · -- Bottom-right: C * -(X * Sinv) + D * Sinv = 1
    have h2 : C * -(X * Sinv) + D * Sinv = (D - C * X) * Sinv := by
      rw [Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    rw [h2, hS]

lemma det_fromBlocks_ne_zero_of_schur {α β R : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R] [Nontrivial R]
    {A Ainv : Matrix α α R} {B X : Matrix α β R}
    {C : Matrix β α R} {D Sinv : Matrix β β R}
    (hA : A * Ainv = 1) (hX : A * X = B) (hS : (D - C * X) * Sinv = 1) :
    (fromBlocks A B C D).det ≠ 0 :=
  det_ne_zero_of_mul_eq_one (fromBlocks_mul_right_inv hA hX hS)

/-- Lifting nonzero determinant from `ZMod 1009` to `ℝ` via `ℤ`: if an integer matrix `M`
has `(M.map (Int.castRingHom (ZMod 1009))).det ≠ 0`, then `(M.map (Int.castRingHom ℝ)).det ≠ 0`. -/
lemma det_real_ne_zero_of_zmod {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℤ)
    (h : (M.map (Int.castRingHom (ZMod 1009))).det ≠ 0) :
    (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
  intro h0
  have hz : ((Int.castRingHom (ZMod 1009)) M.det) ≠ 0 := by
    rw [RingHom.map_det (Int.castRingHom (ZMod 1009)) M]; exact h
  have hr : ((Int.castRingHom ℝ) M.det) = 0 := by
    rw [RingHom.map_det (Int.castRingHom ℝ) M]; exact h0
  have hint : M.det = 0 := by
    simpa using hr
  rw [hint, map_zero] at hz
  exact hz rfl

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker
