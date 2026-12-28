module

public import LogRank.TerminalPrices

/-! Count the retained cells without any regularity condition on column degrees. -/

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


set_option exponentiation.threshold 10000

variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

theorem population_lower (Q : X → Y → Prop) (h : ∀ x, ∀ y ∈ U x, Q x y) :
    ∑ x, (U x).card ≤ Angle.population Q := by
  unfold Angle.population
  simp only [Finset.card_filter]
  rw [Finset.sum_comm (s := (univ : Finset Y))]
  apply sum_le_sum
  intro x _
  rw [← Finset.card_filter]
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ i,h x i hi⟩

theorem rich [Nonempty Y] (hb : 2 ≤ b) (hk : 0 < k) (hf : k.factorial ≤ b)
    (hc : c ≤ b) (hj : j ≤ b) (ht : Counts b j (fun _ => univ) U)
    (hz : encodes g z U b 10 k c) :
    Angle.Rich (b^1201) g := by
  let e := Fintype.equivFin Z
  refine ⟨Fintype.card Z,relabel e z,?_,?_,?_⟩
  · apply (width_to_cap hb hc hz.1).trans
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  · intro x
    rw [← en,relabel_en,Nat.cast_pow]
    exact ((hz.2.2.1 x).cap hb hk).trans (pow_le_pow_right₀ (b_one hb) (by decide))
  apply (ht.fraction hb hj).trans
  apply Nat.mul_le_mul_left
  exact population_lower _ fun x y hy => (hz.2.2.2 x y hy).cheap e hb hf

end LogRank.Rounds
