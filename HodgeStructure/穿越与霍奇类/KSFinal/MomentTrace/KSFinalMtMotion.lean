import KSFinalMtHankel

namespace KSFinal
namespace MomentTrace



open MvPolynomial

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def moving (u : R) (i : ι) : Option ι → R
  | none => u
  | some l => if i = l then 1 else 0

noncomputable def motion (u : R) (f : MvPolynomial (Option ι) R) : R :=
  ∑ i : ι, (eval (moving u i) f - eval (moving 0 i) f)

theorem motion_dvd (u : R) (f : MvPolynomial (Option ι) R) :
    u ∣ motion u f := by
  let J := Ideal.span ({u} : Set R)
  let q := Ideal.Quotient.mk J
  have hu : q u = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr
    (Ideal.subset_span (Set.mem_singleton u))
  unfold motion
  apply Finset.dvd_sum
  intro i _
  have h : q ∘ moving u i = q ∘ moving 0 i := by
    funext l
    cases l <;> simp [moving, hu]
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change q _ = 0
  rw [map_sub, map_eval, h, map_eval, sub_self]

theorem motion_entry (u : R) (i l : ι) :
    motion u ((X none * X (some i)) * X (some l)) =
      if i = l then u else 0 := by
  unfold motion
  rw [Finset.sum_eq_single i]
  · by_cases h : i = l <;> simp [moving, h]
  · intro a _ h
    simp [moving, h]
  · simp

theorem multiple_det (A : Matrix ι ι R) (u : R) (hp : u ^ Fintype.card ι = 0)
    (hd : ∀ i l, u ∣ A i l) : A.det = 0 := by
  choose f hf using hd
  have he : A = u • Matrix.of f := by
    ext i l
    exact hf i l
  rw [he, Matrix.det_smul, hp, zero_mul]

theorem motion_zero {I : Type*} [Fintype I] [DecidableEq I]
    (u : R) (h : u ^ Fintype.card I = 0)
    (f g : I → MvPolynomial (Option ι) R) :
    (Matrix.of fun i l => motion u (f i * g l)).det = 0 :=
  multiple_det _ u h (fun i l => motion_dvd u (f i * g l))

theorem motion_visible {I : Type*} [Fintype I] [DecidableEq I]
    (u : R) (h : u ^ Fintype.card I ≠ 0) (p : I ↪ ι) :
    ∃ f g : I → MvPolynomial (Option ι) R,
      (Matrix.of fun i l => motion u (f i * g l)).det ≠ 0 := by
  refine ⟨fun i => X none * X (some (p i)), fun l => X (some (p l)), ?_⟩
  have he : (Matrix.of fun i l =>
      motion u ((X none * X (some (p i))) * X (some (p l)))) =
      u • (1 : Matrix I I R) := by
    ext i l
    by_cases h' : i = l <;> simp [motion_entry, h']
  rw [he, Matrix.det_smul, Matrix.det_one, mul_one]
  exact h

end MomentTrace
end KSFinal
