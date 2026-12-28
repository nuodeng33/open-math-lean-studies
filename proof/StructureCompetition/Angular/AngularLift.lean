module

public import StructureCompetition.Angular.TurnCounts

/-! Existence of a real-analytic angle lift, with winding number and both orientation counts. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

structure Lift (f : ℂ → ℂ) (φ : ℝ → ℝ) (ν : ℤ) : Prop where
  regular : RegularRays f
  analytic : ∀ t, AnalyticAt ℝ φ t
  value : ∀ t, directed (f (ray t)) (φ t)
  half : ∀ t, φ (t+π)=φ t+(ν:ℝ)*π

variable {d p q : ℕ} {W : Multiset ℂ} {f : ℂ → ℂ} {φ : ℝ → ℝ} {ν : ℤ}

theorem Lift.continuous (h : Lift f φ ν) : Continuous φ :=
  continuous_iff_continuousAt.mpr (fun t => (h.analytic t).continuousAt)

theorem Lift.winding (h : Lift f φ ν) (t : ℝ) : φ (t+2*π)=φ t+(ν:ℝ)*(2*π) := by
  rw [two_mul,←add_assoc,h.half,h.half]
  ring

theorem Lift.periodic (h : Lift f φ 0) : Function.Periodic φ π := by
  intro t
  rw [h.half,Int.cast_zero,zero_mul,add_zero]

theorem product_analytic (hw : ∀ a∈W, a.im≠0) (t : ℝ) : AnalyticAt ℝ (productLift W) t := by
  induction W using Multiset.induction_on with
  | empty => exact analyticAt_const
  | @cons a W ih =>
    rw [show productLift (a ::ₘ W)=fun t => linearPhase a t+productLift W t by
      funext t;simp [productLift]]
    exact (linear_analytic (hw _ (Multiset.mem_cons_self _ _)) t).fun_add
      (ih (fun b hb => hw b (Multiset.mem_cons_of_mem hb)))

theorem product_directed (W : Multiset ℂ) (t : ℝ) :
    directed (W.map (fun a => factor a (ray t))).prod (productLift W t) := by
  induction W using Multiset.induction_on with
  | empty => simp [directed,productLift,ray_zero]
  | @cons a W ih =>
    simp only [productLift,Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons]
    exact (linear_directed a t).mul ih

theorem TurnCounts.add_const (h : TurnCounts d p q φ) (a : ℝ) :
    TurnCounts d p q (fun t => a+φ t) := by
  refine ⟨h.total,fun t => ?_,fun s t x y => ?_,fun s t x y => ?_,fun hd s t x y => ?_⟩
  · rw [h.half,add_assoc]
  · rw [add_sub_add_left_eq_sub];exact h.lower s t x y
  · rw [add_sub_add_left_eq_sub];exact h.upper s t x y
  rw [add_sub_add_left_eq_sub]
  exact h.strict hd s t x y

theorem Planar.lift (h : Planar d f) (hr : RegularRays f) :
    ∃ (φ : ℝ → ℝ) (p q : ℕ), TurnCounts d p q φ ∧ Lift f φ (p-q:ℤ) := by
  obtain ⟨c,W,_,rfl,hw,hf⟩ := h.factorization hr
  obtain ⟨p,q,hc⟩ := product_counts hw
  have ht := hc.add_const c.arg
  refine ⟨_,p,q,ht,hr,fun t => analyticAt_const.fun_add (product_analytic hw t),?_,?_⟩
  · intro t
    rw [hf]
    exact directed.mul (show directed c c.arg from (ray_arg c).symm) (product_directed W t)
  intro t
  simpa only [Int.cast_sub,Int.cast_natCast] using ht.half t

end
end StructureCompetition.Angular
