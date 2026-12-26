import SegmentTransfer.KroneckerDet

/-!
# Chunked Kronecker Matrix Checkers, Multi-Block Schur Complement, and Packed Polynomials

Builds on `SegmentTransfer.KroneckerDet` to provide:
1. Computable `Bool` checkers `checkMatMulId` and `checkMatMulEq` over `ZMod 1009`
   with full soundness proofs via `kronecker_dot_eq` (`--trust=0`, zero `native_decide`).
2. Multi-block Schur complement invertibility `det_blockSchur_ne_zero` for `u` diagonal
   blocks `A_0, ..., A_{u-1}` plus a `K × K` shared block `D`.
3. Base-`2^32` packed `Nat` polynomial operations (`polyPack`, `polyMod`, `polyMulMod`,
   `polyAddMod`, `polyScaleMod`) with exact soundness against `Polynomial (ZMod 1009)`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.KronMat

open Polynomial Matrix
open MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.Kronecker

/-! ## Section 1: Chunked Kronecker Matrix Multiplication Checkers -/

/-- Check that `u` consecutive dot products in `p = aRow * bChunk` match the identity matrix
entries `(i == colBase + u)` modulo 1009. -/
def checkIdChunkLoop (m i colBase p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, u =>
      let got := lane p (u * (2 * m) + (m - 1)) % 1009
      let want := if i == colBase + u then 1 else 0
      (got == want) && checkIdChunkLoop m i colBase p rem (u + 1)

lemma checkIdChunkLoop_spec (m i colBase p : ℕ) :
    ∀ (rem u₀ : ℕ), checkIdChunkLoop m i colBase p rem u₀ = true →
      ∀ u, u₀ ≤ u → u < u₀ + rem →
        lane p (u * (2 * m) + (m - 1)) % 1009 = if i = colBase + u then 1 else 0
  | 0, _, _, _, hu1, hu2 => by omega
  | rem + 1, u₀, h, u, hu1, hu2 => by
      simp only [checkIdChunkLoop, Bool.and_eq_true, beq_iff_eq] at h
      rcases Nat.eq_or_lt_of_le hu1 with rfl | hlt
      · simpa using h.1
      · exact checkIdChunkLoop_spec m i colBase p rem (u₀ + 1) h.2 u (by omega) (by omega)

/-- Check that `u` consecutive dot products in `p = aRow * bChunk` match the `u`-th lane
of `cRow` at offset `colBase + u` modulo 1009. -/
def checkEqChunkLoop (m colBase p cRow : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, u =>
      let got := lane p (u * (2 * m) + (m - 1)) % 1009
      let want := lane cRow (colBase + u) % 1009
      (got == want) && checkEqChunkLoop m colBase p cRow rem (u + 1)

lemma checkEqChunkLoop_spec (m colBase p cRow : ℕ) :
    ∀ (rem u₀ : ℕ), checkEqChunkLoop m colBase p cRow rem u₀ = true →
      ∀ u, u₀ ≤ u → u < u₀ + rem →
        lane p (u * (2 * m) + (m - 1)) % 1009 = lane cRow (colBase + u) % 1009
  | 0, _, _, _, hu1, hu2 => by omega
  | rem + 1, u₀, h, u, hu1, hu2 => by
      simp only [checkEqChunkLoop, Bool.and_eq_true, beq_iff_eq] at h
      rcases Nat.eq_or_lt_of_le hu1 with rfl | hlt
      · exact h.1
      · exact checkEqChunkLoop_spec m colBase p cRow rem (u₀ + 1) h.2 u (by omega) (by omega)

/-- Check all chunks of `B` (valid `chunkValid m _ cnt`) for `k` columns with chunk size `cs`. -/
def checkChunksValid (m k cs : ℕ) (bChunks : Array ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
      let cnt := min cs (k - q * cs)
      chunkValid m (bChunks.getD q 0) cnt && checkChunksValid m k cs bChunks rem (q + 1)

lemma checkChunksValid_spec (m k cs : ℕ) (bChunks : Array ℕ) :
    ∀ (rem q₀ : ℕ), checkChunksValid m k cs bChunks rem q₀ = true →
      ∀ q, q₀ ≤ q → q < q₀ + rem →
        chunkValid m (bChunks.getD q 0) (min cs (k - q * cs)) = true
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, q₀, h, q, h1, h2 => by
      simp only [checkChunksValid, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact checkChunksValid_spec m k cs bChunks rem (q₀ + 1) h.2 q (by omega) (by omega)

/-- Check row `i` against all `nChunks` chunks of `B` for identity matrix `I_n`. -/
def checkRowIdChunks (n cs i aRow : ℕ) (bChunks : Array ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
      let cnt := min cs (n - q * cs)
      let p := aRow * bChunks.getD q 0
      checkIdChunkLoop n i (q * cs) p cnt 0 &&
      checkRowIdChunks n cs i aRow bChunks rem (q + 1)

lemma checkRowIdChunks_spec (n cs i aRow : ℕ) (bChunks : Array ℕ) :
    ∀ (rem q₀ : ℕ), checkRowIdChunks n cs i aRow bChunks rem q₀ = true →
      ∀ q, q₀ ≤ q → q < q₀ + rem →
        ∀ u < min cs (n - q * cs),
          lane (aRow * bChunks.getD q 0) (u * (2 * n) + (n - 1)) % 1009 =
            if i = q * cs + u then 1 else 0
  | 0, _, _, _, h1, h2, _, _ => by omega
  | rem + 1, q₀, h, q, h1, h2, u, hu => by
      simp only [checkRowIdChunks, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact checkIdChunkLoop_spec n i (q₀ * cs) (aRow * bChunks.getD q₀ 0)
          (min cs (n - q₀ * cs)) 0 h.1 u (Nat.zero_le u) (by omega)
      · exact checkRowIdChunks_spec n cs i aRow bChunks rem (q₀ + 1) h.2 q (by omega) (by omega) u hu

/-- Check all rows `0 .. n-1` for `A * B = I_n` mod 1009. -/
def checkAllRowsId (n cs nChunks : ℕ) (aRows bChunks : Array ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, i =>
      let aRow := aRows.getD i 0
      lanesLt aRow n &&
      checkRowIdChunks n cs i aRow bChunks nChunks 0 &&
      checkAllRowsId n cs nChunks aRows bChunks rem (i + 1)

lemma checkAllRowsId_spec (n cs nChunks : ℕ) (aRows bChunks : Array ℕ) :
    ∀ (rem i₀ : ℕ), checkAllRowsId n cs nChunks aRows bChunks rem i₀ = true →
      ∀ i, i₀ ≤ i → i < i₀ + rem →
        lanesLt (aRows.getD i 0) n = true ∧
        ∀ q < nChunks, ∀ u < min cs (n - q * cs),
          lane (aRows.getD i 0 * bChunks.getD q 0) (u * (2 * n) + (n - 1)) % 1009 =
            if i = q * cs + u then 1 else 0
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, i₀, h, i, h1, h2 => by
      simp only [checkAllRowsId, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact ⟨h.1.1, fun q hq u hu =>
          checkRowIdChunks_spec n cs i₀ (aRows.getD i₀ 0) bChunks nChunks 0 h.1.2 q
            (Nat.zero_le q) (by omega) u hu⟩
      · exact checkAllRowsId_spec n cs nChunks aRows bChunks rem (i₀ + 1) h.2 i (by omega) (by omega)

/-- Top-level checker for `A * B = I_n` mod 1009 using 2-level Kronecker substitution. -/
def checkMatMulId (n cs : ℕ) (aRows bChunks : Array ℕ) : Bool :=
  let nChunks := (n + cs - 1) / cs
  decide (1 ≤ n) && decide (n ≤ 256) && decide (1 ≤ cs) &&
  checkChunksValid n n cs bChunks nChunks 0 &&
  checkAllRowsId n cs nChunks aRows bChunks n 0

/-- Matrix over `ZMod 1009` decoded from row-packed `aRows : Array ℕ`. -/
def matOfRows (n m : ℕ) (aRows : Array ℕ) : Matrix (Fin n) (Fin m) (ZMod 1009) :=
  fun i j => ((lane (aRows.getD i.val 0) j.val : ℕ) : ZMod 1009)

/-- Matrix over `ZMod 1009` decoded from column-chunked `bChunks : Array ℕ`. -/
def matOfChunks (m k cs : ℕ) (bChunks : Array ℕ) : Matrix (Fin m) (Fin k) (ZMod 1009) :=
  fun t j => ((chunkEntry m (bChunks.getD (j.val / cs) 0) (j.val % cs) t.val : ℕ) : ZMod 1009)

/-- Soundness of `checkMatMulId`: proves `matOfRows n n aRows * matOfChunks n n cs bChunks = 1`. -/
theorem matMul_eq_one_of_checkMatMulId {n cs : ℕ} {aRows bChunks : Array ℕ}
    (h : checkMatMulId n cs aRows bChunks = true) :
    matOfRows n n aRows * matOfChunks n n cs bChunks = 1 := by
  simp only [checkMatMulId, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn1, hn2⟩, hcs1⟩, hchunks⟩, hrows⟩ := h
  set nChunks := (n + cs - 1) / cs
  ext i j
  rw [Matrix.mul_apply]
  have hq_lt : j.val / cs < nChunks := by
    have h1 : j.val + 1 ≤ n := j.isLt
    have h2 : (j.val / cs) * cs + j.val % cs = j.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j.val cs
    have h3 : (j.val / cs) * cs + cs ≤ n + cs - 1 := by omega
    have h4 : (j.val / cs + 1) * cs ≤ n + cs - 1 := by linarith
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le (by omega)).mpr h4)
  have hu_lt : j.val % cs < min cs (n - (j.val / cs) * cs) := by
    have hmod : j.val % cs < cs := Nat.mod_lt j.val (by omega)
    have hdm : (j.val / cs) * cs + j.val % cs = j.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j.val cs
    have hj : j.val < n := j.isLt
    omega
  have hc_valid := checkChunksValid_spec n n cs bChunks nChunks 0 hchunks
    (j.val / cs) (Nat.zero_le _) (by omega)
  have hr_spec := checkAllRowsId_spec n cs nChunks aRows bChunks n 0 hrows
    i.val (Nat.zero_le _) (by omega)
  have hdot := kronecker_dot_eq hn1 hn2 hr_spec.1 hc_valid hu_lt
  have hchk := hr_spec.2 (j.val / cs) hq_lt (j.val % cs) hu_lt
  have hj_eq : (j.val / cs) * cs + j.val % cs = j.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j.val cs
  rw [hj_eq] at hchk
  have hsum_cast :
      (∑ t : Fin n, matOfRows n n aRows i t * matOfChunks n n cs bChunks t j) =
      (((∑ t : Fin n, lane (aRows.getD i.val 0) t.val *
        chunkEntry n (bChunks.getD (j.val / cs) 0) (j.val % cs) t.val : ℕ)) : ZMod 1009) := by
    simp only [matOfRows, matOfChunks, Nat.cast_sum, Nat.cast_mul]
  rw [hsum_cast, ← hdot]
  have hmod_cast :
      ((lane (aRows.getD i.val 0 * bChunks.getD (j.val / cs) 0)
        (j.val % cs * (2 * n) + (n - 1)) : ℕ) : ZMod 1009) =
      ((lane (aRows.getD i.val 0 * bChunks.getD (j.val / cs) 0)
        (j.val % cs * (2 * n) + (n - 1)) % 1009 : ℕ) : ZMod 1009) := by
    rw [ZMod.natCast_mod]
  rw [hmod_cast, hchk]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

theorem det_ne_zero_of_checkMatMulId {n cs : ℕ} {aRows bChunks : Array ℕ}
    (h : checkMatMulId n cs aRows bChunks = true) :
    (matOfRows n n aRows).det ≠ 0 := by
  have : Fact (1 < 1009) := ⟨by decide⟩
  exact det_ne_zero_of_mul_eq_one (matMul_eq_one_of_checkMatMulId h)

/-! ## Rectangular Checker `A * B = C` mod 1009 -/

def checkRowEqChunks (m k cs aRow cRow : ℕ) (bChunks : Array ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, q =>
      let cnt := min cs (k - q * cs)
      let p := aRow * bChunks.getD q 0
      checkEqChunkLoop m (q * cs) p cRow cnt 0 &&
      checkRowEqChunks m k cs aRow cRow bChunks rem (q + 1)

lemma checkRowEqChunks_spec (m k cs aRow cRow : ℕ) (bChunks : Array ℕ) :
    ∀ (rem q₀ : ℕ), checkRowEqChunks m k cs aRow cRow bChunks rem q₀ = true →
      ∀ q, q₀ ≤ q → q < q₀ + rem →
        ∀ u < min cs (k - q * cs),
          lane (aRow * bChunks.getD q 0) (u * (2 * m) + (m - 1)) % 1009 =
            lane cRow (q * cs + u) % 1009
  | 0, _, _, _, h1, h2, _, _ => by omega
  | rem + 1, q₀, h, q, h1, h2, u, hu => by
      simp only [checkRowEqChunks, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact checkEqChunkLoop_spec m (q₀ * cs) (aRow * bChunks.getD q₀ 0) cRow
          (min cs (k - q₀ * cs)) 0 h.1 u (Nat.zero_le u) (by omega)
      · exact checkRowEqChunks_spec m k cs aRow cRow bChunks rem (q₀ + 1) h.2 q
          (by omega) (by omega) u hu

def checkAllRowsEq (m k cs nChunks : ℕ) (aRows bChunks cRows : Array ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | rem + 1, i =>
      let aRow := aRows.getD i 0
      let cRow := cRows.getD i 0
      lanesLt aRow m &&
      checkRowEqChunks m k cs aRow cRow bChunks nChunks 0 &&
      checkAllRowsEq m k cs nChunks aRows bChunks cRows rem (i + 1)

lemma checkAllRowsEq_spec (m k cs nChunks : ℕ) (aRows bChunks cRows : Array ℕ) :
    ∀ (rem i₀ : ℕ), checkAllRowsEq m k cs nChunks aRows bChunks cRows rem i₀ = true →
      ∀ i, i₀ ≤ i → i < i₀ + rem →
        lanesLt (aRows.getD i 0) m = true ∧
        ∀ q < nChunks, ∀ u < min cs (k - q * cs),
          lane (aRows.getD i 0 * bChunks.getD q 0) (u * (2 * m) + (m - 1)) % 1009 =
            lane (cRows.getD i 0) (q * cs + u) % 1009
  | 0, _, _, _, h1, h2 => by omega
  | rem + 1, i₀, h, i, h1, h2 => by
      simp only [checkAllRowsEq, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact ⟨h.1.1, fun q hq u hu =>
          checkRowEqChunks_spec m k cs (aRows.getD i₀ 0) (cRows.getD i₀ 0) bChunks nChunks 0
            h.1.2 q (Nat.zero_le q) (by omega) u hu⟩
      · exact checkAllRowsEq_spec m k cs nChunks aRows bChunks cRows rem (i₀ + 1) h.2 i
          (by omega) (by omega)

/-- Top-level checker for rectangular `A * B = C` mod 1009 (`A : n × m`, `B : m × k`, `C : n × k`). -/
def checkMatMulEq (n m k cs : ℕ) (aRows bChunks cRows : Array ℕ) : Bool :=
  let nChunks := (k + cs - 1) / cs
  decide (1 ≤ m) && decide (m ≤ 256) && decide (1 ≤ cs) &&
  checkChunksValid m k cs bChunks nChunks 0 &&
  checkAllRowsEq m k cs nChunks aRows bChunks cRows n 0

theorem matMul_eq_of_checkMatMulEq {n m k cs : ℕ} {aRows bChunks cRows : Array ℕ}
    (h : checkMatMulEq n m k cs aRows bChunks cRows = true) :
    matOfRows n m aRows * matOfChunks m k cs bChunks = matOfRows n k cRows := by
  simp only [checkMatMulEq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hm1, hm2⟩, hcs1⟩, hchunks⟩, hrows⟩ := h
  set nChunks := (k + cs - 1) / cs
  ext i j
  rw [Matrix.mul_apply]
  have hq_lt : j.val / cs < nChunks := by
    have h1 : j.val + 1 ≤ k := j.isLt
    have h2 : (j.val / cs) * cs + j.val % cs = j.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j.val cs
    have h3 : (j.val / cs) * cs + cs ≤ k + cs - 1 := by omega
    have h4 : (j.val / cs + 1) * cs ≤ k + cs - 1 := by linarith
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le (by omega)).mpr h4)
  have hu_lt : j.val % cs < min cs (k - (j.val / cs) * cs) := by
    have hmod : j.val % cs < cs := Nat.mod_lt j.val (by omega)
    have hdm : (j.val / cs) * cs + j.val % cs = j.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod j.val cs
    have hj : j.val < k := j.isLt
    omega
  have hc_valid := checkChunksValid_spec m k cs bChunks nChunks 0 hchunks
    (j.val / cs) (Nat.zero_le _) (by omega)
  have hr_spec := checkAllRowsEq_spec m k cs nChunks aRows bChunks cRows n 0 hrows
    i.val (Nat.zero_le _) (by omega)
  have hdot := kronecker_dot_eq hm1 hm2 hr_spec.1 hc_valid hu_lt
  have hchk := hr_spec.2 (j.val / cs) hq_lt (j.val % cs) hu_lt
  have hj_eq : (j.val / cs) * cs + j.val % cs = j.val := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod j.val cs
  rw [hj_eq] at hchk
  have hsum_cast :
      (∑ t : Fin m, matOfRows n m aRows i t * matOfChunks m k cs bChunks t j) =
      (((∑ t : Fin m, lane (aRows.getD i.val 0) t.val *
        chunkEntry m (bChunks.getD (j.val / cs) 0) (j.val % cs) t.val : ℕ)) : ZMod 1009) := by
    simp only [matOfRows, matOfChunks, Nat.cast_sum, Nat.cast_mul]
  rw [hsum_cast, ← hdot]
  have hmod1 :
      ((lane (aRows.getD i.val 0 * bChunks.getD (j.val / cs) 0)
        (j.val % cs * (2 * m) + (m - 1)) : ℕ) : ZMod 1009) =
      ((lane (aRows.getD i.val 0 * bChunks.getD (j.val / cs) 0)
        (j.val % cs * (2 * m) + (m - 1)) % 1009 : ℕ) : ZMod 1009) := by
    rw [ZMod.natCast_mod]
  have hmod2 :
      ((lane (cRows.getD i.val 0) j.val : ℕ) : ZMod 1009) =
      ((lane (cRows.getD i.val 0) j.val % 1009 : ℕ) : ZMod 1009) := by
    rw [ZMod.natCast_mod]
  rw [hmod1, hchk, ← hmod2]
  rfl

/-! ## Section 2: Multi-Block Diagonal + Schur Complement Determinant -/

/-- Block-diagonal matrix on `Σ j : Fin u, Fin (owned j)`. -/
def blockDiag {u : ℕ} {owned : Fin u → ℕ} {R : Type*} [Zero R]
    (A : ∀ j : Fin u, Matrix (Fin (owned j)) (Fin (owned j)) R) :
    Matrix (Σ j : Fin u, Fin (owned j)) (Σ j : Fin u, Fin (owned j)) R :=
  fun p q => if h : p.1 = q.1 then A p.1 p.2 (h ▸ q.2) else 0

lemma blockDiag_mul_eq_one {u : ℕ} {owned : Fin u → ℕ} {R : Type*} [CommRing R]
    (A Ainv : ∀ j : Fin u, Matrix (Fin (owned j)) (Fin (owned j)) R)
    (hA : ∀ j, A j * Ainv j = 1) :
    blockDiag A * blockDiag Ainv = 1 := by
  ext ⟨j₁, r₁⟩ ⟨j₂, r₂⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  have h1 : ∀ j : Fin u,
      (∑ r : Fin (owned j), blockDiag A ⟨j₁, r₁⟩ ⟨j, r⟩ * blockDiag Ainv ⟨j, r⟩ ⟨j₂, r₂⟩) =
      if hj : j = j₁ then
        if hj2 : j₁ = j₂ then (A j₁ * Ainv j₁) r₁ (hj2 ▸ r₂) else 0
      else 0 := by
    intro j
    by_cases hj : j = j₁
    · subst hj
      simp only [↓reduceDIte]
      by_cases hj2 : j = j₂
      · subst hj2
        simp only [↓reduceDIte, blockDiag, Matrix.mul_apply]
      · simp only [hj2, ↓reduceDIte, blockDiag]
        apply Finset.sum_eq_zero; intro r _
        simp
    · simp only [hj, ↓reduceDIte, blockDiag]
      apply Finset.sum_eq_zero; intro r _
      have hne : j₁ ≠ j := Ne.symm hj
      simp [hne]
  simp_rw [h1]
  rw [Finset.sum_eq_single j₁]
  · simp only [↓reduceDIte]
    by_cases hj2 : j₁ = j₂
    · subst hj2
      simp only [↓reduceDIte, hA j₁]
      by_cases hr : r₁ = r₂
      · subst hr; simp
      · have hne : (⟨j₁, r₁⟩ : Σ j, Fin (owned j)) ≠ ⟨j₁, r₂⟩ := by
          intro heq; exact hr (eq_of_heq (Sigma.mk.inj heq).2)
        simp [hr, hne]
    · have hne : (⟨j₁, r₁⟩ : Σ j, Fin (owned j)) ≠ ⟨j₂, r₂⟩ := fun heq => hj2 (congrArg Sigma.fst heq)
      simp [hj2, hne]
  · intro j _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ j₁) h

/-- Multi-block Schur determinant theorem: if `A_j * Ainv_j = 1`, `A_j * X_j = B_j` (each `B_j, X_j`
of size `owned j × K`), and `(D - ∑ j, C_j * X_j) * Sinv = 1`, then the full
`((Σ j, Fin (owned j)) ⊕ Fin K)` block matrix has nonzero determinant. -/
theorem det_multiBlock_schur_ne_zero {u K : ℕ} {owned : Fin u → ℕ}
    {R : Type*} [CommRing R] [Nontrivial R]
    (A Ainv : ∀ j : Fin u, Matrix (Fin (owned j)) (Fin (owned j)) R)
    (B X : ∀ j : Fin u, Matrix (Fin (owned j)) (Fin K) R)
    (C : ∀ j : Fin u, Matrix (Fin K) (Fin (owned j)) R)
    (D Sinv : Matrix (Fin K) (Fin K) R)
    (hA : ∀ j, A j * Ainv j = 1)
    (hX : ∀ j, A j * X j = B j)
    (hS : (D - ∑ j : Fin u, C j * X j) * Sinv = 1) :
    (fromBlocks (blockDiag A) (fun p k => B p.1 p.2 k)
      (fun k p => C p.1 k p.2) D).det ≠ 0 := by
  let Bblk : Matrix (Σ j : Fin u, Fin (owned j)) (Fin K) R := fun p k => B p.1 p.2 k
  let Xblk : Matrix (Σ j : Fin u, Fin (owned j)) (Fin K) R := fun p k => X p.1 p.2 k
  let Cblk : Matrix (Fin K) (Σ j : Fin u, Fin (owned j)) R := fun k p => C p.1 k p.2
  have hAblk : blockDiag A * blockDiag Ainv = 1 := blockDiag_mul_eq_one A Ainv hA
  have hXblk : blockDiag A * Xblk = Bblk := by
    ext ⟨j₁, r₁⟩ k
    rw [Matrix.mul_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single j₁]
    · simp only [blockDiag, ↓reduceDIte, Xblk, Bblk]
      rw [← Matrix.mul_apply, hX j₁]
    · intro j _ hne
      apply Finset.sum_eq_zero; intro r _
      have hne' : j₁ ≠ j := Ne.symm hne
      simp [blockDiag, hne']
    · intro h; exact absurd (Finset.mem_univ j₁) h
  have hCX : Cblk * Xblk = ∑ j : Fin u, C j * X j := by
    ext r c
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply]
  have hSblk : (D - Cblk * Xblk) * Sinv = 1 := by rwa [hCX]
  exact det_fromBlocks_ne_zero_of_schur hAblk hXblk hSblk

/-! ## Section 3: Base-`2^32` Packed Polynomial Arithmetic Mod 1009 -/

/-- Pack a list of natural coefficients into base-`2^32` (taking each mod 1009). -/
def polyPack : List ℕ → ℕ
  | [] => 0
  | c :: cs => (c % 1009) + (polyPack cs <<< 32)

/-- Reduce the first `len` 32-bit lanes of `x` modulo 1009, zeroing all higher lanes. -/
def polyMod : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (x % B32 % 1009) + (polyMod k (x >>> 32) <<< 32)

lemma shiftLeft_32_eq_mul (y : ℕ) : y <<< 32 = y * B32 := by
  rw [Nat.shiftLeft_eq, B32_eq]

private lemma lt_B32_of_lt_1009 {n : ℕ} (h : n < 1009) : n < B32 := by
  unfold B32; omega

lemma polyMod_zero (x : ℕ) : polyMod 0 x = 0 := rfl

lemma polyMod_succ (k x : ℕ) :
    polyMod (k + 1) x = (x % B32 % 1009) + polyMod k (x >>> 32) * B32 := by
  show (x % B32 % 1009) + (polyMod k (x >>> 32) <<< 32) = _
  rw [shiftLeft_32_eq_mul]

lemma lane_polyMod (len x j : ℕ) :
    lane (polyMod len x) j = if j < len then lane x j % 1009 else 0 := by
  induction len generalizing x j with
  | zero => rw [polyMod_zero, lane_zero]; simp
  | succ k ih =>
    rw [polyMod_succ]
    set rest := polyMod k (x >>> 32)
    set head := x % B32 % 1009
    have hlt : head < B32 := lt_B32_of_lt_1009 (Nat.mod_lt _ (by decide))
    cases j with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, lane_eq_div_mod, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    | succ j' =>
      have hdiv : (head + rest * B32) / B32 = rest := by
        rw [Nat.add_mul_div_right _ _ B32_pos, Nat.div_eq_of_lt hlt, zero_add]
      have hlane : lane (head + rest * B32) (j' + 1) = lane rest j' := by
        rw [lane_eq_div_mod, lane_eq_div_mod, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [hlane, ih (x >>> 32) j', lane_shiftRight_32]
      by_cases hj : j' < k
      · simp [hj]
      · simp [hj]

lemma lanesLt_polyMod (len x : ℕ) : lanesLt (polyMod len x) len = true := by
  induction len generalizing x with
  | zero => rw [polyMod_zero]; rfl
  | succ k ih =>
    rw [polyMod_succ]
    simp only [lanesLt, Bool.and_eq_true, decide_eq_true_eq]
    set rest := polyMod k (x >>> 32)
    set head := x % B32 % 1009
    have hlt1009 : head < 1009 := Nat.mod_lt _ (by decide)
    have hltB : head < B32 := lt_B32_of_lt_1009 hlt1009
    constructor
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hltB]
      exact hlt1009
    · rw [Nat.shiftRight_eq_div_pow, ← B32_eq, Nat.add_mul_div_right _ _ B32_pos,
          Nat.div_eq_of_lt hltB, zero_add]
      exact ih (x >>> 32)

/-- Decode a packed `Nat` of degree `< len` into `Polynomial (ZMod 1009)`. -/
noncomputable def polyOfPack (len x : ℕ) : (ZMod 1009)[X] :=
  ∑ j ∈ Finset.range len, C ((lane x j : ℕ) : ZMod 1009) * X ^ j

lemma coeff_polyOfPack (len x j : ℕ) :
    (polyOfPack len x).coeff j = if j < len then ((lane x j : ℕ) : ZMod 1009) else 0 := by
  unfold polyOfPack
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j < len
  · rw [Finset.sum_ite_eq]; simp [hj]
  · rw [Finset.sum_ite_eq]; simp [hj]

/-- Packed polynomial multiplication truncated to `< cap` lanes modulo 1009. -/
def polyMulMod (cap a b : ℕ) : ℕ :=
  polyMod cap (a * b)

/-- Soundness of `polyMulMod`: if `a` and `b` have valid lanes `< 1009` of lengths `la, lb`
with `min la lb ≤ 256`, then for all `k < cap`, the `k`-th coefficient of `polyMulMod cap a b`
equals `((polyOfPack la a) * (polyOfPack lb b)).coeff k` in `ZMod 1009`. -/
theorem coeff_polyMulMod {la lb cap a b : ℕ}
    (hla : la ≤ 256) (ha : lanesLt a la = true) (hb : lanesLt b lb = true)
    (k : ℕ) (hk : k < cap) :
    ((lane (polyMulMod cap a b) k : ℕ) : ZMod 1009) =
      (polyOfPack la a * polyOfPack lb b).coeff k := by
  have ha_s := lanesLt_spec la a ha
  have hb_s := lanesLt_spec lb b hb
  let P : ℕ[X] := ∑ j ∈ Finset.range la, C (lane a j) * X ^ j
  let Q : ℕ[X] := ∑ j ∈ Finset.range lb, C (lane b j) * X ^ j
  have hP_eval : P.eval B32 = a := ha_s.2.2.symm
  have hQ_eval : Q.eval B32 = b := hb_s.2.2.symm
  have hP_coeff : ∀ i, P.coeff i = if i < la then lane a i else 0 := by
    intro i; simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < la <;> (rw [Finset.sum_ite_eq]; simp [hi])
  have hQ_coeff : ∀ i, Q.coeff i = if i < lb then lane b i else 0 := by
    intro i; simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    by_cases hi : i < lb <;> (rw [Finset.sum_ite_eq]; simp [hi])
  have hPQ_lt : ∀ n, (P * Q).coeff n < B32 := by
    intro n
    rw [coeff_mul]
    have hsub : (∑ x ∈ Finset.antidiagonal n, P.coeff x.1 * Q.coeff x.2) =
        ∑ x ∈ (Finset.antidiagonal n).filter (fun p => p.1 < la), P.coeff x.1 * Q.coeff x.2 := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hmem hx
      simp only [Finset.mem_filter, not_and, not_lt] at hx
      have : ¬ x.1 < la := by have := hx hmem; omega
      rw [hP_coeff]; simp [this]
    rw [hsub]
    have hle : ∑ x ∈ (Finset.antidiagonal n).filter (fun p => p.1 < la), P.coeff x.1 * Q.coeff x.2 ≤
        la * (1009 * 1009) := by
      calc ∑ x ∈ (Finset.antidiagonal n).filter (fun p => p.1 < la), P.coeff x.1 * Q.coeff x.2
          ≤ ∑ _x ∈ (Finset.antidiagonal n).filter (fun p => p.1 < la), 1009 * 1009 := by
            apply Finset.sum_le_sum; intro x hx
            have hx1 : x.1 < la := (Finset.mem_filter.mp hx).2
            have h1 : P.coeff x.1 ≤ 1009 := by
              rw [hP_coeff]; simp only [hx1, ↓reduceIte]; exact Nat.le_of_lt (ha_s.1 x.1 hx1)
            have h2 : Q.coeff x.2 ≤ 1009 := by
              rw [hQ_coeff]; split_ifs with h2'
              · exact Nat.le_of_lt (hb_s.1 x.2 h2')
              · omega
            exact Nat.mul_le_mul h1 h2
        _ = ((Finset.antidiagonal n).filter (fun p => p.1 < la)).card * (1009 * 1009) := by simp
        _ ≤ la * (1009 * 1009) := by
            apply Nat.mul_le_mul_right
            have hcard : ((Finset.antidiagonal n).filter (fun p => p.1 < la)).card ≤
                (Finset.range la).card := by
              apply Finset.card_le_card_of_injOn Prod.fst
              · intro x hx; exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
              · intro x hx y hy hxy
                have hx' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
                have hy' := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
                ext
                · exact hxy
                · omega
            simpa using hcard
    unfold B32 at *; omega
  have hmain := eval_div_mod_eq_coeff (P * Q) hPQ_lt k
  rw [eval_mul, hP_eval, hQ_eval] at hmain
  rw [polyMulMod, lane_polyMod]
  simp only [hk, ↓reduceIte, ZMod.natCast_mod, hmain, coeff_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.cast_mul, hP_coeff, hQ_coeff, coeff_polyOfPack, coeff_polyOfPack]
  split_ifs <;> simp

end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.KronMat
