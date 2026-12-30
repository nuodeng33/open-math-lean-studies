import GraftEdge

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]
variable {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
variable {C : Type v} [Fintype C] {P : Type*}
variable {s : I → ℝ} {a b : C → I}

open JointSlope

omit [Fintype I] [Nontrivial I] in
theorem rationalWeights (r : C → ℚ) (hs : ∀ i, ∃ v : ℚ, s i = (v:ℝ)) (i : I) :
    ∃ v : ℚ, allocation s a b (fun e => (r e:ℝ)) i = (v:ℝ) := by
  choose z hz using hs
  let w (e : C) := (-z (b e)/(z (a e)-z (b e))) * (if i = a e then 1 else 0)
                 + (z (a e)/(z (a e)-z (b e))) * (if i = b e then 1 else 0)
  refine ⟨∑ e, r e * w e,?_⟩
  simp only [allocation,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,atom,Pi.add_apply,
    Pi.single_apply,hz,Rat.cast_sum,Rat.cast_mul,w,Rat.cast_add,Rat.cast_div,
    Rat.cast_neg,Rat.cast_sub,apply_ite Rat.cast,Rat.cast_one,Rat.cast_zero]

def installed (s : I → ℝ) (a b : C → I) (y : I → E) (x : E) :=
  ∃ w : I → ℚ, (∀ i, 0 < w i) ∧ (∑ i, w i = 1) ∧
    stable (arc a b) (fun i => (w i:ℝ) * s i) ∧
    (∑ i, (w i:ℝ) • y i) = x

omit [DecidableEq I] in
theorem implement {q : C → E} {x : E} (h : inside q x)
    (L : P → E →ₗ[ℝ] ℝ) (sep : ∀ x y, (∀ p, L p x = L p y) → x = y)
    {y : I → E} (hr : realizes s a b L y q)
    (hp : bipolar (arc a b) s) (hc : connects (arc a b))
    (hs : ∀ i, ∃ v : ℚ, s i = (v:ℝ))
    (hq : ∀ i p, ∃ v : ℚ, L p (q i) = (v:ℝ))
    (hx : ∀ p, ∃ v : ℚ, L p x = (v:ℝ)) :
    installed s a b y x := by
  classical
  choose M hm using hq
  choose v hv using hx
  obtain ⟨r,h₀,h₁,h₂⟩ := rationalize h L sep M v hm hv
  let t (e : C) := (r e:ℝ)
  have ht : ∀ e, 0 < t e := fun e => by change (0:ℝ) < (r e:ℝ); exact_mod_cast h₀ e
  have ha := positive hp hc ht
  have h3 : ∑ e, t e = 1 := by simp [t,←Rat.cast_sum,h₁]
  have h4 := mass hp h3
  have h5 := forceMass ha hp
  have he := check (w:=allocation s a b t) L sep y x
  have hh := (check (w:=t) L sep q x).mpr h₂
  have h6 : (∑ i, allocation s a b t i • y i) = x := by
    apply he.mp
    intro p
    rw [average]
    simp_rw [show ∀ e, bond s (fun i => L p (y i)) (a e) (b e) = L p (q e) from hr p]
    exact hh p
  choose w hw using rationalWeights (a:=a) (b:=b) r hs
  have heq : allocation s a b t = fun i => (w i:ℝ) := funext hw
  rw [heq] at ha h4 h5 h6
  change ∀ i, (0:ℝ) < (w i:ℝ) at h5
  change ∑ i, (w i:ℝ) = 1 at h4
  refine ⟨w,fun i => ?_,?_,ha,h6⟩
  · exact_mod_cast h5 i
  · exact_mod_cast h4

end
end EdgeAssembly
