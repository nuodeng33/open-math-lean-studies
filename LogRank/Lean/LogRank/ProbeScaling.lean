module

public import LogRank.ProbeRecoding

/-! Rescaling the dictionary by a common factor preserves exact evaluation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


def Recoding.enlarge (z : X → Z → ℝ) (d : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    Recoding z (c • z) d where
  op := damp Z d c
  energy := damp_contractive Z d hc
  commutes := by
    intro t
    ext i j
    rw [damp_symm,damp_mul,mul_damped]
    by_cases h : i = j
    · subst j; simp [damp,mul_comm]
    simp [damp,h]
  at_zero := damp_empty c
  degree := by
    intro k f hf a h
    rw [damp_apply,hf a h,mul_zero]
  eval := by
    intro x i f
    change Jet.eval (c • z i - c • z x) ⬝ᵥ _ = _
    rw [← smul_sub,adjoint,damp_symm,damp_eval (zero_lt_one.trans_le hc).ne']
  quad := by
    intro f a
    rw [mulVec_add,mulVec_smul,scale_concat]
  restrict := by
    intro L _ H x hh hm
    rw [damp_symm]
    refine ⟨scale_contract H hh hc,adv_mass_left (damp_contractive Z d hc) H,fun i => ?_⟩
    obtain ⟨hi,he⟩ := (mem_positive _ _).mp (hm i)
    exact (mem_positive _ _).mpr
      ⟨damp_space z x (zero_lt_one.trans_le hc).ne' hi,(damp_empty _ (H.col i)).trans he⟩
  read := by
    intro L H f s
    rw [damp_symm,scale_read]

end LogRank.Rounds
