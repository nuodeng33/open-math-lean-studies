import Chapter10SelectPhysical39
import Chapter10SelectIncidence

/-! The target used for the full 39 equations is the target of the twelve-row system. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual
open Radial (arm degreeAt target)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


open BoxCheck.Four
variable (u : Config)

theorem chosen_rows (y : ℝ) :
    Radial.Rows (frame u) (sextic u y) (quintic u y) (cubicTarget u y) := by
  intro i j hj h₀ h₁ h₂
  by_cases h : j = 3
  · subst j
    rw [dite_eq_left (show 3 = 3 ∧ i < 10 from ⟨rfl,by omega⟩)]
    rfl
  rw [dite_eq_right (fun e => h e.1),lower_target u _ _ (by omega)]
  have options : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases options with rfl|rfl|rfl
  · exact layer_0 _ _ _ _ (by omega) (by omega)
  · exact layer_1 _ _ _ _ (by omega) (by omega)
  · exact layer_2 _ _ _ _ (by omega) (by omega)

theorem chosen_system (y : ℝ) :
    Selection.System (cubicTarget u y) (sextic u y) (quintic u y) u.p.a u.p.l u.p.e := by
  have h₀ : Radial.PureSolve (frame u) (sextic u y) (quintic u y) := by constructor <;> rfl
  have h₁ : Radial.SolvedFirst (frame u) (sextic u y) (quintic u y) := by
    constructor <;> first | rfl | change (2/3)*u.k = 2*u.k/3; ring
  have h₂ : Radial.SolvedSecond (frame u) (sextic u y) (quintic u y) := by
    constructor <;> first | rfl | change (2/3)*u.n = 2*u.n/3; ring
  rw [← u.cube, ← u.prod]
  change Selection.System _ _ _ ((frame u) 0 ^ 3) ((frame u) 0 * (frame u) 3) ((frame u) 7)
  refine Radial.cubic_tests_any (chosen_rows u y) h₀ h₁ h₂ ?_ ?_ ?_ rfl (add_zero _)
  · change intercept u y 2 = _
    norm_num [frame,physicalFrame,intercept,high,upperPositive]
    rw [← u.prod]
    ring
  · change intercept u y 2 + slope u y 2 = _ - _ * intercept u y 2
    norm_num [frame,physicalFrame,intercept,slope,high,upperPositive]
    rw [← u.cube, ← u.prod]
    ring
  · change 1+7*(u.k*u.n)/3 = 1+(7/3)*(u.k*u.n)
    ring

theorem same_target (y : ℝ) : cubicTarget u y = u.p.target y := by
  have h := chosen_system u y
  have g := Selection.target_system u.p y
  have h₀ : quintic u y 36 = u.p.right y 36 := rfl
  have h₁ : quintic u y 37 = u.p.right y 37 := rfl
  have h₂ : quintic u y 38 = u.p.right y 38 := rfl
  have h₃ : quintic u y 39 = u.p.right y 39 := rfl
  have f₀ : sextic u y 36 = u.p.left y 36 := add_comm u.p.h u.p.s
  have f₁ : sextic u y 37 = u.p.left y 37 := add_comm (intercept u y 0) (slope u y 0)
  have f₂ : sextic u y 38 = u.p.left y 38 := add_comm (intercept u y 1) (slope u y 1)
  have f₃ : sextic u y 39 = u.p.left y 39 := add_comm (intercept u y 2) (slope u y 2)
  have f₄ : sextic u y 40 = u.p.left y 40 := by
    change 0 + slope u y 3 = slope u y 3 + intercept u y 3
    rw [top_intercept,add_zero,zero_add]
  have m : Selection.System (cubicTarget u y) (u.p.left y) (u.p.right y) u.p.a u.p.l u.p.e := by
    constructor
    · have e := h.row0
      rw [h₀, f₀] at e
      exact e
    · have e := h.row1
      rw [h₀, h₁, f₀, f₁] at e
      exact e
    · have e := h.row2
      rw [h₁, h₂, f₁, f₂] at e
      exact e
    · have e := h.row3
      rw [h₀, h₂, h₃, f₀, f₂, f₃] at e
      exact e
    · have e := h.row4
      rw [h₁, h₃, f₀, f₁, f₃, f₄] at e
      exact e
    · have e := h.row5
      rw [h₀, h₂, f₀, f₁, f₂, f₄] at e
      exact e
    · have e := h.row6
      rw [h₀, h₁, h₃, f₁, f₂, f₃] at e
      exact e
    · have e := h.row7
      rw [h₁, h₂, f₂, f₃, f₄] at e
      exact e
    · have e := h.row8
      rw [h₂, h₃, f₃, f₄] at e
      exact e
    · have e := h.row9
      rw [h₃, f₄] at e
      exact e
    · have e := h.row10
      rw [h₃] at e
      exact e
    · have e := h.row11
      rw [h₃, f₃] at e
      exact e

  funext i
  fin_cases i
  · exact (sub_add_cancel _ (3:ℝ)).symm.trans ((congrArg (fun t => t+3) (m.row0.symm.trans g.row0)).trans (sub_add_cancel _ (3:ℝ)))
  · exact add_right_cancel (m.row1.symm.trans g.row1)
  · exact m.row2.symm.trans g.row2
  · exact m.row3.symm.trans g.row3
  · exact m.row4.symm.trans g.row4
  · exact m.row5.symm.trans g.row5
  · exact m.row6.symm.trans g.row6
  · exact m.row7.symm.trans g.row7
  · exact m.row8.symm.trans g.row8
  · exact m.row9.symm.trans g.row9

open Selection in
theorem family (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {U V : Set Triple} (hU : U ∈ 𝓝 (center z.x0).param) (hV : V ∈ 𝓝 (0:Triple)) :
    ∃ t : ℝ, 0 < t ∧ mask I t ∈ V ∧ ∃ b : Config,
      b.p = assign z.x0 (finitePos z) (mask I t) ∧ b.p.param ∈ U ∧
      (cubicTarget b z.x0) 9 = 4 ∧
      (∀ v V, membership z I v → membership z I V → (v ≠ V ∨ (v = 0 ∧ V = 0)) →
        let a := chart b z.x0 v V
        model 0 a = nil (cubicTarget b z.x0) ∧
          shape 0 a = ![-1,1,0,-1] ∧ (Strict a ↔ v ≠ V)) ∧
      (∀ a : Marks45.Chart, Radial.Incidence a (cubicTarget b z.x0) → a.1 0 ≠ 0) ∧
      (∀ a c : Marks45.Chart, Radial.Incidence a (cubicTarget b z.x0) →
        Radial.Incidence c (cubicTarget b z.x0) → a.1 = c.1) := by
  obtain ⟨t,ht,hv,hu,hg,_,_⟩ := choose_cluster z r I hU hV
  let b := config _ hg
  refine ⟨t,ht,hv,b,rfl,hu,?_,?_,?_,?_⟩
  · rw [same_target, target_top]
  · intro v V h h' h''
    exact selected_39 b z r I ht.ne' rfl h h' h''
  · intro a e
    rw [same_target] at e
    exact e.unscaled_nonzero b.good
  · intro a c e f
    rw [same_target] at e f
    exact Radial.Incidence.shared_any b.good e f

#print axioms same_target
#print axioms family
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
