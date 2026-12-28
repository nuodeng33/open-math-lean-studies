module

public import LogRank.JetRankRoom

/-! Projecting onto shortened evaluation vectors preserves a prescribed physical degree cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X Y : Type} {k : ℕ}

def trimEval (k : ℕ) (z : Z → ℝ) (w : Key Z d) :=
  if w.val.length ≤ k then eval z w else 0

theorem trimEval_degree (k : ℕ) (z : Z → ℝ) : DegreeLE (d := d) (trimEval k z) k := by
  intro w h
  exact ite_eq_right h.not_ge

theorem span_degree {b : X → Key Z d → ℝ} (hb : ∀ i, DegreeLE (b i) k)
    {v : Key Z d → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range b)) : DegreeLE v k := by
  intro w h
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact hb i w h
  | zero => rfl
  | add u v _ _ hu hv => rw [Pi.add_apply,hu,hv,add_zero]
  | smul a u _ hu => rw [Pi.smul_apply,hu,smul_zero]

variable [Fintype Z]

theorem trimEval_dot (z : Z → ℝ) {v : Key Z d → ℝ} (hv : DegreeLE v k) :
    trimEval k z ⬝ᵥ v = eval z ⬝ᵥ v := by
  apply sum_congr rfl
  intro w _
  rcases le_or_gt w.val.length k with h|h
  · rw [trimEval,ite_eq_left h]
  rw [hv _ h,mul_zero,mul_zero]

variable [Fintype X]

theorem trim_fit (z : X → Z → ℝ) (x : X) (f : Y → Key Z d → ℝ)
    (hk : ∀ y, DegreeLE (f y) k) :
    ∃ g : Y → Key Z d → ℝ,
      listRank g = listRank (fun y i => eval (z i-z x) ⬝ᵥ f y) ∧
      ∀ y, DegreeLE (g y) k ∧ g y ⬝ᵥ g y ≤ f y ⬝ᵥ f y ∧
      g y (empty Z d) = f y (empty Z d) ∧
      ∀ i, eval (z i-z x) ⬝ᵥ g y = eval (z i-z x) ⬝ᵥ f y := by
  let b (i : X) : Key Z d → ℝ := trimEval k (z i-z x)
  obtain ⟨D⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range b))
  let g (y : Y) := D.op *ᵥ f y
  have hg (y : Y) : g y ∈ Submodule.span ℝ (Set.range b) := D.image.le ⟨f y,rfl⟩
  have hd (y : Y) : DegreeLE (g y) k := span_degree (fun _ => trimEval_degree _ _) (hg y)
  have ht (y : Y) (i : X) : b i ⬝ᵥ g y = eval (z i-z x) ⬝ᵥ f y := by
    have hi : b i ∈ Submodule.span ℝ (Set.range b) := Submodule.subset_span ⟨i,rfl⟩
    rw [show g y = D.op *ᵥ f y from rfl,Compression.adjoint,D.trans,D.fix hi]
    exact trimEval_dot _ (hk y)
  have he (y : Y) (i : X) : eval (z i-z x) ⬝ᵥ g y = eval (z i-z x) ⬝ᵥ f y :=
    (trimEval_dot _ (hd y)).symm.trans (ht y i)
  refine ⟨g,?_,fun y => ⟨hd y,dim_frame_short D (f y),?_,he y⟩⟩
  · rw [listRank_measure b g hg]
    simp only [ht]
  simpa only [sub_self,eval_zero,one_dot] using he y x

end LogRank.Jet
