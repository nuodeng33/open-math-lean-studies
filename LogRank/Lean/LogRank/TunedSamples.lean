module

public import LogRank.TunedGrid
public import LogRank.BlendFixed

/-! The terminal polynomial and the retained sets of columns supply the exact masks used on the sampled table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tuned

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Jet Rounds Compression
variable {s j a z N l p v : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 10000

variable [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Z] {z : X → Z → ℝ} {U : X → Finset Y}

theorem sample (hb : 32 ≤ b) (hr : r ≤ 2^(b^3)) (hx : 2^depth b ≤ Fintype.card X)
    (hy : 2^depth b ≤ Fintype.card Y) (hf : k ≤ b)
    (hc : c ≤ b) (hj : j ≤ b) (ht : Counts b j (fun _ => univ) U)
    (hz : Fitted f z U b 10 k c) :
    Angle.Sparse f (Grid.side (2*r) (depth b)) := by
  let e := Fintype.equivFin Z
  let w := relabel e ((b:ℝ) • z)
  have h₂ : 2 ≤ b := by omega
  have h₀ : 0 < b^22 := by positivity
  refine ⟨Fintype.card Z,5*b^22,orders b,2^(b^1029),cols b,w,1,
    ((4*(↑(b^22):ℝ))⁻¹),Angle.Cheap (b^22) f w,by norm_num,by unfold orders;positivity,
    ?_,Angle.rep_cost h₀,fun _ _ h => h.cert h₀,by positivity,?_,live hb hr,
    (fits_grid hb).trans hy,(screen hb (width_to_cap h₂ hc hz.1)).trans_le hx⟩
  · intro x
    unfold w
    rw [← en,relabel_en,Pi.smul_apply,Square.en_factor,orders]
    push_cast
    have hh := mul_le_mul_of_nonneg_left (hz.2.1 x)
      (by positivity : (0:ℝ) ≤ 8*(5*(b:ℝ)^22*1)*(b:ℝ)^2)
    rw [← mul_assoc (8 * _) ((b:ℝ)^2)]
    exact hh.trans_eq (by ring)
  exact (retention h₂ hj ht).trans (Nat.mul_le_mul_left _ (population_lower _
    fun x y hy => mask_bound (hz.2.2 x y hy) e h₂ hf))

end LogRank.Tuned
