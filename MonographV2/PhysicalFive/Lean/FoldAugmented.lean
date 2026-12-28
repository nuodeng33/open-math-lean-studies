import FoldCoordinates
import FoldDiagonal
import MixedVelocity

/-! The same rank-one inverse that gives the ray velocity also supplies
the original FoldTest, in a common source and target splitting. -/
namespace MF25.RayJet
open StructureCompetition.Transition45 Filter Topology Set
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P × X → Y} {p : P} {x k : X} {f : X → Y} {c : Y}
    {σ : X →L[ℝ] ℝ} {J : Y →L[ℝ] X}

theorem aug_projection (dk : fderiv ℝ f x k = 0) (sk : σ k = 1)
    (hJ : Function.LeftInverse J (aug f x k σ)) (u : X) :
    J (fderiv ℝ f x u) = u - σ u • k := by
  have pk : J (quad f x k) = k := by rw [← aug_kernel dk sk]; exact hJ k
  have e := hJ u
  rw [aug_apply,map_add,map_smul,pk] at e
  exact eq_sub_of_add_eq e

variable [CompleteSpace P] [CompleteSpace X] [CompleteSpace Y]

theorem aug_cross (hf : AnalyticAt ℝ f x) (ha : AnalyticAt ℝ F (p,x))
    (fiber : ∀ u, F (p,u) = f u - c)
    (dk : fderiv ℝ f x k = 0) (sk : σ k = 1)
    (hJ : Function.LeftInverse J (aug f x k σ))
    {A : X ≃L[ℝ] Track × ℝ} {B : Y ≃L[ℝ] Track × ℝ}
    (ak : A k = (0,1)) (bs : ∀ y, (B y).2 = σ (J y)) :
    quad (measured (reorder A B F) 0) (p,A x) (direction P 0) = 1 := by
  let N := σ ∘L J
  have h := analytic_reorder A B ha
  have hm : AnalyticAt ℝ (measured (reorder A B F) 0) (p,A x) :=
    ((normal (0 : Track →L[ℝ] ℝ)).analyticAt _).comp h
  have eq : (fun t : ℝ => measured (reorder A B F) 0 ((p,A x)+t • direction P 0)) =
      fun t => N (f (x+t • k) - c) := by
    funext t
    change normal (0 : Track →L[ℝ] ℝ)
        (B (F (p+t • (0:P),A.symm (A x + t • ((0,1):Track × ℝ))))) = _
    rw [normal_zero,smul_zero,add_zero,←ak,map_add,map_smul,A.symm_apply_apply,
      A.symm_apply_apply,fiber]
    exact bs _
  have hg : AnalyticAt ℝ (fun t : ℝ => f (x+t • k)) 0 :=
    hf.comp_of_eq (analytic_line x k) (by simp)
  rw [← line_acc _ hm,eq,acc_affine hg N c,line_acc k hf]
  change σ (J (quad f x k)) = 1
  rw [← aug_kernel dk sk,hJ _,sk]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
theorem mixed_of_aug (dx : Module.finrank ℝ X = 39) (dy : Module.finrank ℝ Y = 39)
    (hf : AnalyticAt ℝ f x) (ha : AnalyticAt ℝ F (p,x)) (hz : F (p,x) = 0)
    (fiber : ∀ u, F (p,u) = f u - c)
    (df : ∀ u, fderiv ℝ F (p,x) (0,u) = fderiv ℝ f x u)
    (dk : fderiv ℝ f x k = 0) (sk : σ k = 1)
    (hJ : Function.LeftInverse J (aug f x k σ)) :
    MixedTest F p x (fun q => σ (J (fderiv ℝ F (p,x) (q,0)))) := by
  obtain ⟨A,ak,asnd⟩ := adapted_coordinates dx sk
  obtain ⟨e,_,eJ⟩ := inverse_equiv (dx.trans dy.symm) hJ
  let B := e.symm.trans A
  have be (y) : B y = A (J y) := congrArg A (eJ y)
  have bs (y) : (B y).2 = σ (J y) := by rw [be,asnd]
  have diag (u : Track × ℝ) :
      fderiv ℝ (reorder A B F) (p,A x) (0,u) = (u.1,0) := by
    rw [reorder_derivative A B ha,df,be,aug_projection dk sk hJ,map_sub,map_smul,
      ak,←asnd,A.apply_symm_apply]
    apply Prod.ext <;> simp
  have h0 : reorder A B F (p,A x) = 0 := by simp [reorder,hz]
  refine ⟨A,B,0,0,split_test (analytic_reorder A B ha) h0 diag
    (aug_cross hf ha fiber dk sk hJ ak bs),fun q => ?_⟩
  rw [normal_zero,reorder_derivative A B ha,map_zero,bs]

#print axioms aug_projection
#print axioms aug_cross
#print axioms mixed_of_aug
end
end MF25.RayJet
