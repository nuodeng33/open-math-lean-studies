module

public import LogRank.TagSelect

/-! Cleaned functionals belong to the old positive moment space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)
variable [DecidableEq J] {z : X → Z → ℝ} {x : X}

theorem clean_mem (hd : k+1 ≤ d) (hL : L ≠ 0) (ht : t ≠ 0) (hx : z x = 0)
    {v : Key (Z ⊕ J) d → ℝ} (hv : v ∈ positive (tagged M z L t) (.inl x)) :
    cleanMoment M L t v ∈ positive z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rw [cleanMoment]
    simp only [read_pick M hd hL ht hx]
    rw [anchor M hx,sub_zero,down_erase]
    rcases i with i|⟨j,i⟩
    · simp only [Sum.elim_inl,zero_smul,sum_const_zero,sub_zero,tagged]
      simpa only [hx,sub_zero] using positive_eval (d := d) z x i
    simp only [Sum.elim_inr,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',mem_univ,ite_true]
    convert Submodule.zero_mem (positive (d := d) z x) using 1
    exact sub_self _
  | zero => simp [cleanMoment,down]
  | add v w _ _ hv hw =>
    have he : down (v+w) = down v + down w := rfl
    simp only [cleanMoment,he,add_dotProduct,add_smul,Finset.sum_add_distrib] at *
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ hv hw
  | smul c v _ hv =>
    have he : down (c • v) = c • down v := rfl
    simp only [cleanMoment,he,smul_dotProduct,smul_eq_mul,← smul_smul,← Finset.smul_sum,
      ← smul_sub] at *
    exact Submodule.smul_mem _ c hv

end LogRank.NilTest
