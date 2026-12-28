module

public import LogRank.GradeRead

/-! A fresh coordinate measures the difference between two projected probes on the allowed words. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (A : X → Matrix (Key Z d) (Key Z d) ℝ)
    {S : ℝ} (x : X)

variable [Fintype Z] {γ : ℝ}

theorem charge_eval (hw : RangeOK w G) (hS : 0 < S)
    (hA : ∀ i p, (A i).col p ∈ pos w G (γ • z) i)
    (i : X) (p u : Key Z d) (hu : wt w u ≤ G) :
    let v := Jet.eval (addLetters w G z A S i - addLetters w G z A S x)
    charge γ S (low (next w G) G v) p u =
      mix (damp Z d γ *ᵥ ((A x).col p - (A i).col p)) (Jet.eval (z i-z x)) u := by
  intro v
  apply short_agree w G hu
  intro a c hg hl
  rw [leftD_apply,Pi.smul_apply,smul_eq_mul,read_weight w G z A S x hw hA i p a c hg hl]
  change _ = (damp Z d γ *ᵥ ((A x).col p - (A i).col p)) a * Jet.eval (z i-z x) c
  rw [damp_apply,Pi.sub_apply]
  change _ = _ * (A x a p - A i a p) * Jet.eval (z i-z x) c
  have hs : (-S⁻¹) * ((S * A i a p - S * A x a p) * Jet.eval (z i-z x) c) =
      (A x a p - A i a p) * Jet.eval (z i-z x) c := by
    rw [← mul_sub, mul_assoc S, neg_mul, inv_mul_cancel_left₀ hS.ne', ← neg_mul, neg_sub]
  rw [hs,mul_assoc]

theorem charge_generator (hw : RangeOK w G) (hS : 0 < S) (hγ : γ ≠ 0)
    (hA : ∀ i p, (A i).col p ∈ pos w G (γ • z) i)
    (i : X) (p : Key Z d) :
    let v := Jet.eval (addLetters w G z A S i - addLetters w G z A S x)
    mix (damp Z d γ *ᵥ (A x).col p) ((J Z d)ᵀ *ᵥ v) -
      charge γ S (low (next w G) G v) p ∈ broad w G z x := by
  dsimp only
  rw [addLetters_eval]
  have hv := broad_translate w G z x i (damp_broad w G z i hγ
    ((pos_mem ..).mp (hA i p)).1)
  obtain ⟨v,hv,he⟩ := hv
  refine ⟨v,hv,fun u hu => ?_⟩
  rw [Pi.sub_apply,charge_eval w G z A x hw hS hA i p u hu,mulVec_sub,mix_sub,
    Pi.sub_apply,sub_sub_cancel]
  exact he u hu

end LogRank.Grade
