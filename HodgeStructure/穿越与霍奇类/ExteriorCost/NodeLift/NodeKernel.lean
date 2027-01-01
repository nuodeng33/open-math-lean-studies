import NodeRepair

open Matrix
namespace NodeLift
variable {R ι C : Type*} [CommRing R] [CommRing C]
  [DecidableEq ι] [Fintype ι]

theorem trace_span (X H : Matrix ι ι R) (e : R) :
    e*(X.adjugate * H).trace ∈ Submodule.span R (cofactors X e) := by
  simp only [trace,diag_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [Matrix.mul_apply,Finset.mul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [←mul_assoc,mul_comm (e*_)]
  exact Submodule.smul_mem _ (H j i) (Submodule.subset_span ⟨(i,j),rfl⟩)

theorem trace_reduction (ρ : R →+* C) (X H : Matrix ι ι R) :
    ρ ((X.adjugate * H).trace) =
       ((ρ.mapMatrix X).adjugate * ρ.mapMatrix H).trace := by
  rw [←RingHom.map_adjugate,←map_mul]
  simp only [trace,diag_apply,map_sum]
  rfl

theorem lift_trace (ρ : R →+* C) (hr : Function.Surjective ρ)
    (e : R) (ann : ∀ a : R, ρ a = 0 → e*a = 0) (X : Matrix ι ι R)
    (a : R) (ha : ρ a ∈ Submodule.span C (cofactors (ρ.mapMatrix X) 1)) :
    e*a ∈ Submodule.span R (cofactors X e) := by
  obtain ⟨U,hU⟩ := span_trace _ _ _ ha
  rw [one_mul] at hU
  choose lift hlift using hr
  let H : Matrix ι ι R := U.map lift
  have hu : ρ.mapMatrix H = U := by ext i j; exact hlift _
  have hz := ann (a - (X.adjugate * H).trace)
      (by rw [map_sub,hU,trace_reduction,hu,sub_self])
  rw [mul_sub,sub_eq_zero] at hz
  rw [hz]
  exact trace_span X H e

end NodeLift
