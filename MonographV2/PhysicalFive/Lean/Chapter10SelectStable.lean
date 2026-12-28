import Chapter10SelectCluster
import Chapter10SelectTable
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Stability of the full twelve unscaled upper rows, with no a priori
bound on the twelve unknowns of a nearby solution. -/
namespace StructureCompetition.Physical45.CompensationRoots.Selection
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 2500000

abbrev Vec12 := Fin 12 → ℝ

def upperAction (x : Vec12) : Vec12 :=
  ![(-1)*x 0 + (4)*x 5 + (-49255331191/183184128)*x 9 + (-18689/516)*x 10 + (-5)*x 11,
    (-1)*x 0 + (-1)*x 1 + (3)*x 5 + (4)*x 6 + (722765496949/47261505024)*x 9 + (-4079945/133128)*x 10,
    (-1)*x 1 + (-1)*x 2 + (3)*x 6 + (4)*x 7 + (-1822588148885/23630752512)*x 9 + (-716665/66564)*x 10,
    x 0 + (-1)*x 2 + (-1)*x 3 + (-1)*x 5 + (3)*x 7 + (4)*x 8 + (-5779574809787/47261505024)*x 9 + (-3618497/133128)*x 10,
    (-1)*x 0 + x 1 + (-1)*x 3 + (-1)*x 4 + (-1)*x 6 + (3)*x 8 + (749710316303/2953844064)*x 9 + (525385/11094)*x 10,
    x 0 + (-1)*x 1 + x 2 + (-1)*x 4 + x 5 + (-1)*x 7 + (-1608044132563/11815376256)*x 9 + (-485453/33282)*x 10,
    x 1 + (-1)*x 2 + x 3 + x 5 + x 6 + (-1)*x 8 + (213201583279/2953844064)*x 9 + (166144/16641)*x 10,
    x 2 + (-1)*x 3 + x 4 + x 6 + x 7 + (-8721459691/11815376256)*x 9 + (145567/33282)*x 10,
    x 3 + (-1)*x 4 + x 7 + x 8 + (-793928173/68694048)*x 9 + (-436/129)*x 10,
    x 4 + x 8 + (-8/9)*x 10,
    x 8 + (-4/3)*x 10,
    x 3 + (-1)*x 8 + (-783751277/274776192)*x 9 + (-671/387)*x 10 + (-2)*x 11]

def upperRhs (w : Fin 10 → ℝ) : Vec12 :=
  ![w 0 - 3,w 1 + 5,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,2,0]

def upperOperator : Vec12 →L[ℝ] Vec12 :=
  LinearMap.toContinuousLinearMap ({
    toFun := upperAction
    map_add' := by
      intro x y
      funext i
      fin_cases i <;> norm_num [upperAction] <;> ring
    map_smul' := by
      intro c x
      funext i
      fin_cases i <;> norm_num [upperAction,smul_eq_mul] <;> ring
  } : Vec12 →ₗ[ℝ] Vec12)

def upperSeed (p : Datum) (y : ℝ) : Vec12 :=
  ![p.left y 36,p.left y 37,p.left y 38,p.left y 39,p.left y 40,
    p.right y 36,p.right y 37,p.right y 38,p.right y 39,p.a,p.l,p.e]

def asF (x : Vec12) : ℕ → ℝ
  | 36 => x 0
  | 37 => x 1
  | 38 => x 2
  | 39 => x 3
  | 40 => x 4
  | _ => 0

def asG (x : Vec12) : ℕ → ℝ
  | 36 => x 5
  | 37 => x 6
  | 38 => x 7
  | 39 => x 8
  | _ => 0

theorem upper_seed (p : Datum) (y : ℝ) :
    upperOperator (upperSeed p y) = upperRhs (p.target y) := by
  have h := target_system p y
  funext i
  fin_cases i
  · exact h.row0
  · exact h.row1
  · exact h.row2
  · exact h.row3
  · exact h.row4
  · exact h.row5
  · exact h.row6
  · exact h.row7
  · exact h.row8
  · exact h.row9
  · exact h.row10
  · exact h.row11

theorem upper_unique (p : Datum) (y : ℝ) {x : Vec12}
    (h : upperOperator x = upperRhs (p.target y)) : x = upperSeed p y := by
  have e : System (p.target y) (asF x) (asG x) (x 9) (x 10) (x 11) := by
    exact ⟨congrFun h 0,
      congrFun h 1,
      congrFun h 2,
      congrFun h 3,
      congrFun h 4,
      congrFun h 5,
      congrFun h 6,
      congrFun h 7,
      congrFun h 8,
      congrFun h 9,
      congrFun h 10,
      congrFun h 11⟩
  have k := unique e (target_system p y)
  funext i
  fin_cases i
  · exact k.f36
  · exact k.f37
  · exact k.f38
  · exact k.f39
  · exact k.f40
  · exact k.g36
  · exact k.g37
  · exact k.g38
  · exact k.g39
  · exact k.α
  · exact k.t
  · exact k.e

theorem upper_invertible : upperOperator.IsInvertible := by
  have inj : Function.Injective upperOperator := by
    intro x b h
    let p := center 0
    have e := upper_unique p 0 (x:=x-b+upperSeed p 0)
      (by rw [map_add,map_sub,h,sub_self,zero_add,upper_seed])
    exact sub_eq_zero.mp (add_right_cancel (e.trans (zero_add _).symm))
  have surj := (LinearMap.injective_iff_surjective (f:=upperOperator.toLinearMap)).mp inj
  exact ⟨ContinuousLinearEquiv.ofBijective upperOperator (LinearMap.ker_eq_bot.mpr inj)
    (LinearMap.range_eq_top.mpr surj),rfl⟩

theorem stable_upper (p : Datum) (y : ℝ) (hg : Good p.param)
    {U : Set Vec12} (hU : U ∈ 𝓝 (upperSeed p y)) :
    ∀ᶠ q in 𝓝 (upperOperator, upperRhs (p.target y)),
      q.1.IsInvertible ∧ ∀ x : Vec12, q.1 x = q.2 →
        x ∈ U ∧ 0 < x 9 ∧ 0 < 1+(77/9)*x 10 ∧
        ∀ k : ℝ, k^3 = x 9 → k ≠ 0 := by
  let b := upperRhs (p.target y)
  let c := (upperOperator,b)
  let get := fun q : (Vec12 →L[ℝ] Vec12) × Vec12 => q.1.inverse q.2
  have hi := upper_invertible
  have hc : ContinuousAt get c := by
    have i : ContinuousAt ContinuousLinearMap.inverse upperOperator :=
      (hi.contDiffAt_map_inverse (n:=1)).continuousAt
    have l : ContinuousAt (fun q : (Vec12 →L[ℝ] Vec12) × Vec12 => q.1.inverse) c :=
      i.comp_of_eq continuousAt_fst rfl
    exact l.clm_apply continuousAt_snd
  have h0 : get c = upperSeed p y := hi.inverse_apply_eq.mpr (upper_seed p y).symm
  have t : Tendsto get (𝓝 c) (𝓝 (upperSeed p y)) := by
    rw [← h0]
    exact hc
  have a : ∀ᶠ x in 𝓝 (upperSeed p y), 0 < x 9 :=
    (continuous_apply (9:Fin 12)).continuousAt.eventually (lt_mem_nhds hg.1)
  have v : ∀ᶠ x in 𝓝 (upperSeed p y), 0 < 1+(77/9)*x 10 := by
    have e : Continuous (fun x : Vec12 => 1 + (77/9)*x 10) := by fun_prop
    exact e.continuousAt.eventually (lt_mem_nhds hg.2.2.2)
  have left : Tendsto Prod.fst (𝓝 c) (𝓝 upperOperator) := continuousAt_fst
  filter_upwards [left.eventually hi.eventually_nhds,t.eventually (eventually_mem_set.mpr hU),
    t.eventually a,t.eventually v] with q inv hq ha hv
  refine ⟨inv,?_⟩
  intro x hx
  have he : get q = x := inv.inverse_apply_eq.mpr hx.symm
  rw [← he]
  refine ⟨hq,ha,hv,?_⟩
  intro k hk hz
  rw [hz,zero_pow (by decide : 3 ≠ 0)] at hk
  exact ha.ne hk

#print axioms stable_upper
end
end StructureCompetition.Physical45.CompensationRoots.Selection
