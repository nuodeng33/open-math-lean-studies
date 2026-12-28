module

public import LogRank.LongMaskPrice

/-! Terminal richness with a degree bound and no global factorial condition. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Jet Compression
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Y]
  {b k c j : ℕ} {g : X → Y → Bool} {z : X → Z → ℝ} {U : X → Finset Y}
set_option exponentiation.threshold 10000

theorem rich_long_scale {a : ℝ} (hb : 2 ≤ b) (ha : 0 < a)
    (hf : (k:ℝ) ≤ a^2) (hs : a^2 ≤ (b:ℝ)^51)
    (hc : c ≤ b) (hj : j ≤ b) (ht : Counts b j (fun _ => univ) U)
    (hz : Fitted g z U b 10 k c) :
    Angle.Rich (b^1201) g := by
  let e := Fintype.equivFin Z
  refine ⟨Fintype.card Z,relabel e (a • z),?_,?_,?_⟩
  · apply (width_to_cap hb hc hz.1).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  · intro x
    rw [← en,relabel_en,Pi.smul_apply]
    exact long_radius hs (z x) (hz.2.1 x)
  apply (ht.fraction hb hj).trans
  apply Nat.mul_le_mul_left
  exact population_lower _ fun x y hy => (hz.2.2 x y hy).cheap_long e hb ha hf

theorem rich_long (hb : 2 ≤ b) (hk : 0 < k) (hf : k ≤ b)
    (hc : c ≤ b) (hj : j ≤ b) (ht : Counts b j (fun _ => univ) U)
    (hz : Fitted g z U b 10 k c) :
    Angle.Rich (b^1201) g := by
  have ha : 0 < (b:ℝ) := by exact_mod_cast hk.trans_le hf
  have hk' : (k:ℝ) ≤ (b:ℝ)^2 :=
    (show (k:ℝ) ≤ b by exact_mod_cast hf).trans (le_self_pow₀ (b_one hb) (by decide))
  exact rich_long_scale hb ha hk' (pow_le_pow_right₀ (b_one hb) (by decide)) hc hj ht hz

theorem rich_long_degree (hb : 2 ≤ b) (hk : 0 < k) (hf : k ≤ b^51)
    (hc : c ≤ b) (hj : j ≤ b) (ht : Counts b j (fun _ => univ) U)
    (hz : Fitted g z U b 10 k c) :
    Angle.Rich (b^1201) g := by
  have ha : 0 < Real.sqrt (k:ℝ) := by positivity
  have he := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)
  exact rich_long_scale hb ha he.symm.le
    (he.trans_le (by exact_mod_cast hf)) hc hj ht hz

end LogRank.Rounds
