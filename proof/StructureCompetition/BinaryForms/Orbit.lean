module

public import StructureCompetition.BinaryForms.Duality

/-! Orthogonal changes of binary variables act on angles by t ↦ ε t + b with ε = ±1. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {f g u : ℝ → ℝ} {a b e : ℝ}

def Related (f g : ℝ → ℝ) : Prop :=
  ∃ a b e : ℝ, a≠0 ∧ |e|=1 ∧ ∀ t, f t=a*g (e*t+b)

theorem Related.refl (f : ℝ → ℝ) : Related f f :=
  ⟨1,0,1,one_ne_zero,abs_one,fun t => by simp⟩

theorem Related.symm (h : Related f g) : Related g f := by
  obtain ⟨a,b,e,ha,he,h⟩ := h
  refine ⟨a⁻¹,-e*b,e,inv_ne_zero ha,he,fun t => ?_⟩
  have hi : e*(e*t+ -e*b)+b=t := by
    linarith only [congrArg (fun z => z*(t-b)) (signed_square he)]
  rw [h,hi,inv_mul_cancel_left₀ ha]

theorem Related.trans (h : Related f g) (k : Related g u) : Related f u := by
  obtain ⟨a,b,e,ha,he,h⟩ := h
  obtain ⟨x,y,z,hx,hz,k⟩ := k
  refine ⟨a*x,z*b+y,z*e,mul_ne_zero ha hx,by rw [abs_mul,hz,he,one_mul],fun t => ?_⟩
  rw [h,k,mul_assoc,show z*(e*t+b)+y=z*e*t+(z*b+y) by ring]

theorem chart_motion (he : |e|=1) (a b t : ℝ) :
    chart b (e*chart b t+a)=chart b (e*t+a) := by
  obtain ⟨j,hj⟩ := chart_shift b t
  conv_rhs => rw [hj]
  rcases eq_or_eq_neg_of_abs_eq he with rfl|rfl
  · simp only [one_mul,add_right_comm (chart b t) (j • π)]
    exact (toIocMod_add_zsmul pi_pos _ _ _).symm
  rw [show (-1:ℝ)*(chart b t+j • π)+a= -1*chart b t+a-j • π by ring]
  exact (toIocMod_sub_zsmul pi_pos _ _ _).symm

theorem move_inverse (he : |e|=1) {t : ℝ} (ht : t∈Ioc b (b+π)) (a : ℝ) :
    chart b (e*chart b (e*t+a)+ -e*a)=t := by
  have hi : e*(e*t+a)+ -e*a=t := by
    linarith only [congrArg (fun z => z*t) (signed_square he)]
  rw [chart_motion he,hi,chart_self ht]

theorem scale_unit (hp : spectral d P=1) (hq : spectral d Q=1) (he : |e|=1)
    (h : ∀ t, traceForm d P t=a*traceForm d Q (e*t+b)) : |a|=1 := by
  obtain ⟨x,_,hx⟩ := spectral_contact d P
  obtain ⟨y,_,hy⟩ := spectral_contact d Q
  have heq : e*(e*(y-b))+b=y := by
    linarith only [congrArg (fun z => z*(y-b)) (signed_square he)]
  have hl := trace_le d P (e*(y-b))
  rw [h,heq,abs_mul,hy,hq,hp,mul_one] at hl
  rw [h,abs_mul,hp] at hx
  exact le_antisymm hl (hx.symm.trans_le (mul_le_of_le_one_right (abs_nonneg _)
    ((trace_le _ _ _).trans hq.le)))

theorem same_contact_count (hp : spectral d P=1) (hq : spectral d Q=1)
    (h : Related (traceForm d P) (traceForm d Q)) :
    (contacts d P).ncard=(contacts d Q).ncard := by
  obtain ⟨a,b,e,_,he,hh⟩ := h
  have ha := scale_unit hp hq he hh
  let c := -(π/2)
  have loc (x) : chart c x∈period := by rw [period_chart];exact chart_mem _ _
  refine Set.ncard_congr (fun t _ => chart c (e*t+b)) (fun t ht => ⟨loc _,?_⟩)
    (fun x y hx hy heq => ?_) (fun y hy => ?_)
  · have hv := ht.2
    rw [Active,hh,abs_mul,ha,one_mul] at hv
    rw [Active,trace_chart]
    exact hv
  · have hv := congrArg (fun t => chart c (e*t+ -e*b)) heq
    have tx : x∈Ioc c (c+π) := period_chart ▸ hx.1
    have ty : y∈Ioc c (c+π) := period_chart ▸ hy.1
    exact (move_inverse he tx b).symm.trans (hv.trans (move_inverse he ty b))
  let z := chart c (e*(y-b))
  have h₁ : chart c (e*z+b)=y := by
    have heq : e*(e*(y-b))+b=y := by
      linarith only [congrArg (fun z => z*(y-b)) (signed_square he)]
    unfold z
    rw [chart_motion he,heq,chart_self (show y∈Ioc c (c+π) from period_chart ▸ hy.1)]
  refine ⟨z,⟨loc _,?_⟩,h₁⟩
  rw [Active,hh,abs_mul,ha,one_mul,←trace_chart d Q c,h₁]
  exact hy.2

end
end StructureCompetition.BinaryForms
