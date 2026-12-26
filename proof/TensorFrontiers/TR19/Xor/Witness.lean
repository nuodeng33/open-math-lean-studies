module

public import TensorFrontiers.TR19.Xor.Witness.Entries
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.OfFn

/-!
# An arbitrary-order witness from octonion multiplication

The eight contractions together preserve the product of input lengths.
Each one therefore has spectral norm at most one, including coordinate
zero, whose squared Frobenius norm is the count of the zero-XOR tuples.
-/

@[expose] public section
set_option autoImplicit false

open TensorFrontiers.TR19.Pencil TensorFrontiers.TR19.Small
open TensorFrontiers.TR19.Small.Octonion
open scoped Matrix

namespace TensorFrontiers.TR19.Xor

variable {d a : ℕ}

private theorem source_eq (i j : Fin 8) : source j i.val = index i j := by
  apply Fin.ext
  change (j.val ^^^ i.val) % 8 = i.val ^^^ j.val
  rw [Nat.xor_comm]
  exact Nat.mod_eq_of_lt (index i j).isLt

private theorem cancel_xor (i j : ℕ) : i ^^^ (i ^^^ j) = j := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem reverse_index (i j : Fin 8) : index i (index i j) = j := by
  apply Fin.ext
  exact cancel_xor _ _

/-- The ordinary XOR of all zero-based coordinates of a tensor index. -/
def tupleXor (n : Fin d → ℕ) (a : Index n) : ℕ :=
  (List.ofFn fun i => (a i).val).foldr (· ^^^ ·) 0

private theorem source_test (i j : Fin 8) (t : ℕ) :
    t = (source j i.val).val ↔ i.val ^^^ t = j.val := by
  rw [source_eq]
  change t = i.val ^^^ j.val ↔ _
  exact ⟨fun h => by rw [h, cancel_xor], fun h => by rw [← h, cancel_xor]⟩

theorem coordinate_sq (n : Fin d → ℕ) (hu : ∀ i, n i ≤ 8) (j : Fin 8) (a : Index n) :
    tensor n j a ^ 2 = if tupleXor n a = j.val then 1 else 0 := by
  induction d generalizing j with
  | zero =>
    by_cases hj : j = 0
    · simp [tupleXor, tensor, entry, hj]
    have he : 0 ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [tupleXor, tensor, entry, hj, he]
  | succ d ih =>
    let m := fun i : Fin d => n i.succ
    let v : Index m := fun i => a i.succ
    let k := source j (a 0).val
    have hs : tensor n j a =
        (sign (digit (a 0).val) k : ℝ) * tensor m k v := by
      simp [tensor, entry, k, m, v]
    have he : tupleXor m v = k.val ↔ (a 0).val ^^^ tupleXor m v = j.val :=
      source_test (Fin.castLE (hu 0) (a 0)) j (tupleXor m v)
    have ht : tupleXor n a = (a 0).val ^^^ tupleXor m v := by
      simp [tupleXor, List.ofFn_succ, m, v]
    rw [hs, mul_pow, sign_sq, one_mul, ih m (fun i => hu i.succ) k v, ht]
    simp only [he]

/-- The dynamic count equals direct enumeration, with no sign multiplicity. -/
theorem counts_eq_card (n : Fin d → ℕ) (hu : ∀ i, n i ≤ 8) (j : Fin 8) :
    counts d n j = (Finset.univ.filter fun a : Index n => tupleXor n a = j.val).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [← tensor_mass, frobSq]
  simp_rw [coordinate_sq n hu j]
  exact Finset.sum_boole _ _

private theorem component (ha : a ≤ 8) (x : Fin a → ℝ) (y : Fin 8 → ℝ) (j : Fin 8) :
    (y ᵥ* slice (full ha (le_refl 8)) x) j =
      ∑ i : Fin a, x i * ((sign (digit i.val) (source j i.val) : ℝ) * y (source j i.val)) := by
  simp only [Matrix.vecMul, dotProduct, slice, Matrix.sum_apply, Matrix.smul_apply,
    full, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let u := Fin.castLE ha i
  have hd : digit i.val = u := Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le ha))
  have hs : source j i.val = index u j := source_eq u j
  rw [hd, hs]
  change (∑ k : Fin 8, y k * (x i * row u k j)) = _
  rw [Fintype.sum_eq_single (index u j)]
  · rw [row, reverse_index, Pi.single_eq_same]
    ring
  intro k hk
  have he : j ≠ index u k := by
    intro h
    exact hk (by rw [h, reverse_index])
  simp [row, he]

theorem contractions (n : Fin d → ℕ) (hu : ∀ i, n i ≤ 8)
    (x : Inputs n) (hx : unitInputs n x) :
    vecSq (fun j => contract n (tensor n j) x) = 1 := by
  induction d with
  | zero => simp [vecSq, contract, tensor, entry, Index]
  | succ d ih =>
    let m := fun i : Fin d => n i.succ
    let y : Fin 8 → ℝ := fun j => contract m (tensor m j) (fun i => x i.succ)
    have hy : vecSq y = 1 := ih m (fun i => hu i.succ) (fun i => x i.succ) (fun i => hx i.succ)
    have he : (fun j => contract n (tensor n j) x) =
        y ᵥ* slice (full (hu 0) (le_refl 8)) (x 0) := by
      funext j
      rw [tensor_step, component]
    rw [he, full_norm, hy, mul_one]
    exact hx 0

theorem spectral_le (n : Fin d → ℕ) (hp : ∀ i, 0 < n i) (hu : ∀ i, n i ≤ 8)
    (j : Fin 8) : spectral n (tensor n j) ≤ 1 := by
  obtain ⟨x, hx, he⟩ := spectral_attained n hp (tensor n j)
  rw [← he, ← sq_le_one_iff_abs_le_one]
  exact (Finset.single_le_sum (f := fun k => contract n (tensor n k) x ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq (contractions n hu x hx)

/-- The mass counted by the zero coordinate is achievable at unit spectral bound. -/
theorem available {d : ℕ} (n : Fin d → ℕ) (hp : ∀ i, 0 < n i) (hu : ∀ i, n i ≤ 8) :
    ∃ T : Tensor n, frobSq n T = (counts d n 0 : ℝ) ∧ spectral n T ≤ 1 :=
  ⟨tensor n 0, tensor_mass n 0, spectral_le n hp hu 0⟩

end TensorFrontiers.TR19.Xor
