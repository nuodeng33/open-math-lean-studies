module

public import LogRank.DeepIteration

/-! A protocol under a fourth-power rank threshold, with all row fits exact. -/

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



variable {v : ℕ} {g : X → Y → Bool} [Fintype X] [Fintype Y]

set_option exponentiation.threshold 20000

theorem deep_rich [Nonempty Y] (hv : 2^(32768*(m+1)^2) ≤ v)
    (hb : b = v^(m+1)) (hr : (bitMatrix g).rank ≤ b^m) : Angle.Rich (b^1201) g := by
  have hk : 1 ≤ m+1 := by omega
  have room := deep_room hk hv hb
  have h₂ : 2 ≤ b := le_trans (by decide) (room_base room)
  have hsign := (Paths.signed_rank g).trans (initial_size hr h₂)
  obtain ⟨z,hz⟩ := deep_start v h₂ hr
  obtain ⟨V,inst,u,U,counts,hZ,_,hen,hfit⟩ :=
    deep_many hk hv hb hsign le_rfl (last_cap hk) hz
  rw [Nat.zero_add] at hen
  obtain ⟨hc,hL,hj⟩ := long_size_bound hk room
  exact rich_long h₂ (last_pos _ hk) hL hc hj counts
    ⟨hZ,fun x => (hen x).trans (allowance_final hb h₂),hfit⟩

theorem deep_protocol (hv : 2^(32768*(m+1)^2) ≤ v)
    (hb : b = v^(m+1)) (hr : (bitMatrix g).rank ≤ b^m) : Computes g (b^8500) := by
  have room := deep_room (by omega : 1 ≤ m+1) hv hb
  have h₁ : 32 ≤ b := room_base room
  have hp : 2 ≤ b := by omega
  have hmin : 32 ≤ b^1201 := h₁.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 1201))
  have hm : m ≤ b := by
    have h := length_price (2*(m+1))
    exact room_nat room (by omega : m ≤ limit (2*(m+1)))
  apply Computes.weaken _ (cost_to_cap hp)
  apply Angle.rich_lists_protocol hmin (height_to_cap hp hm hr)
  intro l r
  exact Or.inl (deep_rich hv hb ((rank_pullInputs g l r).trans hr))

end LogRank.Rounds
