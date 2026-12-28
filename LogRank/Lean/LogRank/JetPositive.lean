module

public import LogRank.JetErase

/-! Removing the constant gives exactly the span of positive-degree evaluations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {X : Type} (z : X → Z → ℝ) (x : X)

def positive : Angle.Functions (Key Z d) :=
  Submodule.span ℝ (Set.range (fun i : X => erase (eval (d := d) (z i - z x))))

theorem erase_eval (t : Z → ℝ) :
    erase (eval t) = eval t - one Z d := by
  rw [erase,eval_empty,one_smul]

theorem positive_eval (i : X) : erase (eval (z i - z x)) ∈ positive (d := d) z x :=
  Submodule.subset_span ⟨i,rfl⟩

theorem positive_erase_mem {v : Key Z d → ℝ} (hv : v ∈ space z x) :
    erase v ∈ positive z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact positive_eval z x i
  | zero => simp [erase]
  | add v w _ _ hv hw =>
    rw [show erase (v+w) = erase v + erase w by
      simp only [erase,Pi.add_apply,add_smul]; abel]
    exact Submodule.add_mem _ hv hw
  | smul c v _ hv =>
    rw [show erase (c • v) = c • erase v by
      simp only [erase,Pi.smul_apply,smul_eq_mul,mul_smul,smul_sub]]
    exact Submodule.smul_mem _ c hv

theorem mem_positive {v : Key Z d → ℝ} :
    v ∈ positive z x ↔ v ∈ space z x ∧ v (empty Z d) = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i,rfl⟩ := hv
      exact ⟨by dsimp only; rw [erase_eval]; exact Submodule.sub_mem _ (eval_mem z x i) (one_mem z x),
        erase_empty _⟩
    | zero => exact ⟨Submodule.zero_mem _,rfl⟩
    | add v w _ _ hv hw =>
      exact ⟨Submodule.add_mem _ hv.1 hw.1,by rw [Pi.add_apply,hv.2,hw.2,add_zero]⟩
    | smul c v _ hv =>
      exact ⟨Submodule.smul_mem _ c hv.1,by rw [Pi.smul_apply,hv.2,smul_zero]⟩
  rintro ⟨hv,he⟩
  simpa only [erase,he,zero_smul,sub_zero] using positive_erase_mem z x hv

variable [Fintype Z]

theorem F_range : LinearMap.range (F (d := d) z x).mulVecLin = positive z x := by
  ext v
  rw [mem_positive]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨F_mem _ _ _,F_empty _ _ _⟩
  rintro ⟨hv,he⟩
  exact ⟨v,F_fix z x hv he⟩

theorem F_eval (i : X) :
    F (d := d) z x *ᵥ eval (z i-z x) = eval (z i-z x) - one Z d := by
  rw [F_apply,E_eval,erase_eval]

theorem F_one : F z x *ᵥ one Z d = 0 := by
  rw [F_apply,E_one,erase,empty_one,one_smul,sub_self]

end LogRank.Jet
