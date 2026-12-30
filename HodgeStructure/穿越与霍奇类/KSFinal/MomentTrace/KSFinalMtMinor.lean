import KSFinalMtAverage
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Nilpotent.Basic

namespace KSFinal
namespace MomentTrace



variable {R S : Type*} [CommRing R] [CommRing S]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem det_unit_perturb (C : Matrix I I R) {u : R} (hu : IsNilpotent u) :
    IsUnit (1 + u • C).det := by
  have h : IsNilpotent (u • C) := by
    obtain ⟨n, hn⟩ := hu
    exact ⟨n, by rw [smul_pow, hn, zero_smul]⟩
  exact h.isUnit_one_add.map Matrix.detMonoidHom

/-- A lifted diagonal socle minor cannot vanish above its contact order. -/
theorem minor_survives (q : R →+* S) (s u : R) (hu : IsNilpotent u)
    (hk : ∀ a : R, q a = 0 → ∃ c, a = s * (u * c))
    (hs : s ^ Fintype.card I ≠ 0) (A : Matrix I I R)
    (ha : ∀ i j, q (A i j) = if i = j then q s else 0) :
    A.det ≠ 0 := by
  have hd (i j : I) : ∃ c, A i j - s * (1 : Matrix I I R) i j = s * (u * c) := by
    apply hk
    by_cases e : i = j <;> simp [ha, Matrix.one_apply, e]
  choose f hf using hd
  let C := Matrix.of f
  have he : A = s • (1 + u • C) := by
    ext i j
    simpa only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, mul_add, C,
      Matrix.of_apply, add_comm] using sub_eq_iff_eq_add.mp (hf i j)
  rw [he, Matrix.det_smul]
  intro hz
  exact hs ((det_unit_perturb C hu).mul_right_cancel (hz.trans (zero_mul _).symm))

theorem jet_minor (q : R →+* S) (t : R) (j : ℕ) (ht : IsNilpotent t)
    (hk : ∀ a : R, q a = 0 → t ^ (j+1) ∣ a)
    (hs : t ^ (j * Fintype.card I) ≠ 0) (A : Matrix I I R)
    (ha : ∀ i l, q (A i l) = if i = l then q (t ^ j) else 0) :
    A.det ≠ 0 := by
  refine minor_survives q (t ^ j) t ht ?_ (by simpa only [pow_mul] using hs) A ha
  intro a h
  obtain ⟨c, hc⟩ := hk a h
  exact ⟨c, by rw [hc, pow_succ, mul_assoc]⟩

end MomentTrace
end KSFinal
