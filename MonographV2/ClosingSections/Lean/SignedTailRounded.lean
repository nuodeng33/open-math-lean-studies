import SignedTailLinear
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Same signed polynomial coefficients as the exact product, but an
arbitrary certified outward upper bound for the new tail. This is the
form needed when original 152-bit/200-bit arithmetic intervals are
converted to exact dyadic witnesses. -/
def TaylorModel.mulWithBound (x y : TaylorModel ι κ) (B : ℝ) : TaylorModel ι (Option κ) :=
  { (x.mul y) with k := fun o => match o with
    | none => B
    | some j => x.c*y.k j+y.c*x.k j }

theorem TaylorModel.mulWithBound_eval (x y : TaylorModel ι κ) (B : ℝ)
    (hB : x.linearNorm*y.otherNorm+y.linearNorm*x.otherNorm+x.otherNorm*y.otherNorm ≤ B)
    (v : ι→ℝ) (u : κ→ℝ) (hv : ∀ i, |v i|≤1) (hu : ∀ j, |u j|≤1) :
    ∃ u' : Option κ→ℝ, (∀ o, |u' o|≤1) ∧ (∀ j, u' (some j)=u j) ∧
    (x.mulWithBound y B).eval v u' = x.eval v u * y.eval v u := by
  obtain ⟨u0,hu0,hpres,he⟩ := x.mul_eval y v u hv hu
  let r := x.linearNorm*y.otherNorm+y.linearNorm*x.otherNorm+x.otherNorm*y.otherNorm
  have hr : 0≤r := by
    unfold r TaylorModel.linearNorm TaylorModel.otherNorm
    positivity
  have hb : 0≤B:=hr.trans hB
  let u' : Option κ→ℝ := fun o => match o with
    | none => if B=0 then 0 else r*(u0 none)/B
    | some j => u0 (some j)
  have htail : B*u' none=r*u0 none := by
    unfold u'
    by_cases h : B=0
    · have hr0 : r=0 := le_antisymm (h ▸ hB) hr
      simp [h,hr0]
    · simp only [ite_eq_right h]
      field_simp
  refine ⟨u',fun o=>?_, hpres, ?_⟩
  · cases o with
    | some j => exact hu0 (some j)
    | none =>
      unfold u'
      by_cases h : B=0
      · simp [h]
      · rw [ite_eq_right h,abs_div,abs_of_nonneg hb,abs_mul,abs_of_nonneg hr]
        exact (div_le_one (lt_of_le_of_ne hb (Ne.symm h))).mpr
          ((mul_le_of_le_one_right hr (hu0 none)).trans hB)
  · rw [←he]
    unfold TaylorModel.eval TaylorModel.tails
    simp only [TaylorModel.mulWithBound, TaylorModel.mul, Fintype.sum_option]
    -- Linear and quadratic pieces are identical; only the fresh term changes.
    have h1 : (∑ j : κ, (x.c*y.k j+y.c*x.k j)*u' (some j)) =
      ∑ j : κ, (x.c*y.k j+y.c*x.k j)*u0 (some j) := by rfl
    rw [htail,h1]
    rfl

/-- Symmetrizing a quadratic matrix does not change evaluation.
Hence the original checker can use symmetric H instead of the
nonsymmetric rank-one form without silently adding assumptions. -/
theorem quadratic_sym (H : ι→ι→ℝ) (v : ι→ℝ) :
    (∑ i, ∑ j, ((H i j+H j i)/2)*v i*v j) =
      ∑ i, ∑ j, H i j*v i*v j := by
  have he (i j : ι) : ((H i j+H j i)/2)*v i*v j =
      (H i j*v i*v j+H j i*v j*v i)/2 := by ring
  simp_rw [he,←Finset.sum_div,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j=>H j i*v j*v i)]
  ring

#print axioms TaylorModel.mulWithBound_eval
#print axioms quadratic_sym
end
end ChapterSixVolume
