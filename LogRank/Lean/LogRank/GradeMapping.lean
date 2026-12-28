module

public import LogRank.GradeGrowth
public import LogRank.ProbeScaling

/-! An exact change of coordinates preserves both the grade and the enlarged moment subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}

structure Morph (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (u : V → ℕ) (z' : X → V → ℝ)
    (d : ℕ) extends Recoding z z' d where
  keeps : ∀ {B f}, Low w B f → Low u B (op *ᵥ f)
  pulls : ∀ (x : X) {v}, v ∈ pos u G z' x → opᵀ *ᵥ v ∈ pos w G z x

def Morph.ident (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (d : ℕ) :
    Morph w G z w z d where
  toRecoding := Recoding.refl z d
  keeps := by simp [Recoding.refl]
  pulls := by simp [Recoding.refl]

def Morph.chain (e : Morph w G z u z' d) (h : Morph u G z' u' z'' d) :
    Morph w G z u' z'' d where
  toRecoding := e.toRecoding.chain h.toRecoding
  keeps := by
    intro B f hf
    change Low u' B ((h.op * e.op) *ᵥ f)
    rw [← mulVec_mulVec]
    exact h.keeps (e.keeps hf)
  pulls := by
    intro x v hv
    change (h.op * e.op)ᵀ *ᵥ v ∈ _
    rw [transpose_mul,← mulVec_mulVec]
    exact e.pulls x (h.pulls x hv)

def Morph.scale (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (d : ℕ) {c : ℝ}
    (hc : 1 ≤ c) : Morph w G z w (c • z) d where
  toRecoding := Recoding.enlarge z d hc
  keeps := by
    intro B f hf a ha
    change (damp Z d c *ᵥ f) a = 0
    rw [damp_apply,hf a ha,mul_zero]
  pulls := by
    intro x v hv
    change (damp Z d c)ᵀ *ᵥ v ∈ _
    rw [damp_symm]
    exact damp_pos _ _ _ _ (zero_lt_one.trans_le hc).ne' hv

def letterMap (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (R : X → Square.Op Z d) (S : ℝ) :
    Recoding z (addLetters w G z R S) d where
  op := J Z d
  energy := fun f => (Square.J_en f).le
  commutes := by
    intro c
    ext u v
    rw [damp_mul,mul_damped,transpose_apply]
    by_cases hv : v = old u
    · subst v
      rw [Square.old_length,mul_comm]
    simp [J,hv]
  at_zero := Square.J_empty
  degree := by intro _ _ h; exact Square.J_degree h
  eval := by
    intro x i f
    rw [dotProduct_mulVec,← mulVec_transpose,addLetters_eval]
  quad := Square.J_quadratic
  restrict := by
    intro L _ H x hc hh
    have hp := (J_contractive Z d).trans
    refine ⟨?_,adv_mass_left hp _,fun i => ?_⟩
    · intro v
      rw [Moment.test,← mulVec_mulVec]
      exact (hp _).trans (hc v)
    obtain ⟨hi,h0⟩ := (mem_positive _ _).mp (hh i)
    apply (mem_positive _ _).mpr
    exact ⟨addLetters_space w G z R S x hi,
      show ((J Z d)ᵀ *ᵥ H.col i) _ = _ by rw [J_read,old_empty,h0]⟩
  read := fun H f s => funext (Square.read_old H f s)

end LogRank.Grade
