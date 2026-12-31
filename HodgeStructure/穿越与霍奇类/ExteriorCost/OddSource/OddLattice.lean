import OddWeights

namespace OddSource
open Finset

variable {ι A : Type*} [Fintype ι] [CommGroup A]

def reads (rows : Set (ι → ℤ)) (z : ι → A) : Prop :=
  ∀ v ∈ rows, (∏ i, z i ^ v i) = 1

theorem readsSpan {rows : Set (ι → ℤ)} {z : ι → A} (hr : reads rows z)
    {v : ι → ℤ} (hv : v ∈ Submodule.span ℤ rows) : (∏ i, z i ^ v i) = 1 := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact hr v hv
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, hx, hy, one_mul]
  | smul a x _ hx =>
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    have hmul : ∀ i, z i ^ (a * x i) = (z i ^ x i) ^ a := by
      intro i
      rw [mul_comm, zpow_mul]
    simp only [hmul, Finset.prod_zpow, hx, one_zpow]

theorem unitRead [DecidableEq ι] {rows : Set (ι → ℤ)} {z : ι → A}
    (hr : reads rows z) {i : ι} {a : ℤ} (hi : Pi.single i a ∈ Submodule.span ℤ rows) :
    z i ^ a = 1 := by
  have h := readsSpan hr hi
  rw [prod_eq_single i] at h
  · simpa only [Pi.single_eq_same] using h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zpow_zero]
  · intro h
    exact (h (mem_univ _)).elim

theorem fullRead {rows : Set (ι → ℤ)} {z : ι → A}
    (hr : reads rows z) (hall : Submodule.span ℤ rows = ⊤) : z = 1 := by
  classical
  funext i
  have h := unitRead hr (i := i) (a := 1) (by rw [hall]; exact Submodule.mem_top)
  simpa only [zpow_one, Pi.one_apply] using h

theorem coprimeRead [DecidableEq ι] {rows : Set (ι → ℤ)} {z : ι → A}
    (hr : reads rows z) (i : ι) {c d : ℕ} (hcd : c.Coprime d)
    (hv : Pi.single i (c : ℤ) ∈ Submodule.span ℤ rows) (hd : z i ^ d = 1) : z i = 1 := by
  have h := unitRead hr hv
  rw [zpow_natCast] at h
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcd
    (orderOf_dvd_iff_pow_eq_one.mpr h) (orderOf_dvd_iff_pow_eq_one.mpr hd))

end OddSource
