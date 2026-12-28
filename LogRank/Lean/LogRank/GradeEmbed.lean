module

public import LogRank.GradeMapping

/-! Embed a complete old word without spending extra weight. -/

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

theorem keep_J {f : Key Z d → ℝ} (G : ℕ) (hf : Low w B f) :
    Low (next w G) B (J Z d *ᵥ f) := by
  intro a ha
  refine sum_eq_zero fun c _ => ?_
  by_cases he : a = old c
  · rw [he,wt_old] at ha
    exact mul_eq_zero_of_right _ (hf c ha)
  exact mul_eq_zero_of_left (by simp [J,he]) _

def Morph.append (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (R : X → Square.Op Z d)
    (S : ℝ) : Morph w G z (next w G) (addLetters w G z R S) d where
  toRecoding := letterMap w G z R S
  keeps := by intro B f hf; exact keep_J G hf
  pulls := by intro x v hv; exact addLetters_pos w G z R S x hv

def move (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ : ℝ) {β : ℝ}
    (R : X → Square.Op Z d) (S : ℝ) (hβ : 1 ≤ β) :
    Morph w G z (next w G) (enlarge w G z γ β R S) d :=
  (Morph.scale w G z d hβ).chain (Morph.append w G (β • z) (probes w G z γ β R) S)

theorem beta_ge {γ β : ℝ} (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) : 1 ≤ β := by
  have hg := zero_lt_one.trans_le hγ
  rw [hβ]
  exact le_add_of_nonneg_right (by positivity)

theorem raise_pos (x : X) {c : ℝ} (hc : c ≠ 0) {v : Key Z d → ℝ}
    (hv : damp Z d c *ᵥ v ∈ pos w G z x) : v ∈ pos w G (c • z) x := by
  have h := damp_pos w G (c • z) x (inv_ne_zero hc) (v := damp Z d c *ᵥ v)
  rw [inv_smul_smul₀ hc] at h
  have he : damp Z d c⁻¹ *ᵥ damp Z d c *ᵥ v = v := by
    funext a
    rw [damp_apply,damp_apply,inv_pow,inv_inv,mul_inv_cancel_left₀ (pow_ne_zero _ hc)]
  exact he ▸ h hv

end LogRank.Grade
