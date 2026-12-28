module

public import LogRank.JetDampEval
public import LogRank.ProbeExtension

/-! Damping a coefficient before a split damps both resulting words separately. -/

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

open Square Moment


theorem degree_tensor (c : ℝ) (M : Matrix (Key Z d) (Key Z d × Key Z d) ℝ)
    (hm : ∀ u v w : Key Z d, u.val.length + v.val.length ≠ w.val.length → M w (u,v) = 0)
    (f g : Key Z d → ℝ) :
    damp Z d c *ᵥ (M *ᵥ tens f g) =
      M *ᵥ tens (damp Z d c *ᵥ f) (damp Z d c *ᵥ g) := by
  funext w
  rw [damp_apply]
  simp only [mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun ⟨u,v⟩ _ => ?_
  by_cases h : u.val.length + v.val.length = w.val.length
  · change _ = M w (u,v) * ((damp Z d c *ᵥ f) u * (damp Z d c *ᵥ g) v)
    rw [damp_apply,damp_apply,← h,pow_add,mul_inv]
    change _ * (M w (u,v) * (f u * g v)) = _
    ring
  simp only [hm u v w h,zero_mul,mul_zero]

theorem scale_concat (c : ℝ) (f g : Key Z d → ℝ) :
    damp Z d c *ᵥ concat f g = concat (damp Z d c *ᵥ f) (damp Z d c *ᵥ g) := by
  apply degree_tensor c (merge Z d)
  intro a b w h
  exact merge_zero _ _ _ (fun he => h (by rw [he,List.length_append]))

theorem scale_mix (c : ℝ) (f g : Key Z d → ℝ) :
    damp Z d c *ᵥ mix f g = mix (damp Z d c *ᵥ f) (damp Z d c *ᵥ g) :=
  degree_tensor c (cut Z d)ᵀ cut_length f g

end LogRank.Rounds
