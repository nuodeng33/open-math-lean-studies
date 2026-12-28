module

public import LogRank.SmallTestRank

/-! A quantitative bound for rank at most b to a fixed power. -/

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


variable {g : X → Y → Bool} [Fintype X] [Fintype Y] {a s : ℕ}

omit [Fintype Y] in
theorem many_rounds (hb : 2^limit s ≤ b) (ha : a ≤ s) (hr : (Paths.signed g).rank ≤ b^a)
    (hk : 0 < k) (hl : lastLength j k ≤ s) (h : encodes g z T b (j+10) k c) :
    ∃ (V : Type) (_inst : Fintype V) (u : X → V → ℝ) (U : X → Finset Y),
      Counts b (work j k) T U ∧ encodes g u U b 10 (lastLength j k) (liftedSize j k c) := by
  induction j generalizing k c Z T with
  | zero =>
    exact ⟨Z,inferInstance,z,T,Counts.self h.2.1 _,h⟩
  | succ j ih =>
    obtain ⟨V,inst,u,U,hC,hU⟩ := reduce_sign hb ha hr hk (two_k_le hl) (by omega) h
    rw [show j+1+10-1 = j+10 by omega] at hU
    rw [lastLength] at hl
    obtain ⟨V',inst',u',U',hC',hU'⟩ := ih (by omega) hl hU
    exact ⟨V',inst',u',U',hC.trans hC',hU'⟩

def startAt (m : ℕ) := 2 ^ limit (4^(m+1))

theorem fixed_slots (m : ℕ) :
    lastLength (m+1) 1 ≤ 4^(m+1) ∧ m+1 ≤ 4^(m+1) ∧ work (m+1) 1 ≤ 4^(m+1) := by
  have h := work_le (m+1) 1
  rw [length_eq,mul_one] at h ⊢
  exact ⟨le_rfl,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _),by omega⟩

set_option exponentiation.threshold 10000

theorem explicit_rich [Nonempty Y] (hb : startAt m ≤ b)
    (hr : (bitMatrix g).rank ≤ b^m) : Angle.Rich (b^1201) g := by
  unfold startAt at hb
  obtain ⟨hl,hm,hw⟩ := fixed_slots m
  have hp : 2 ≤ b := le_trans (by decide) (room_base hb)
  have hsign := (Paths.signed_rank g).trans (initial_size hr hp)
  obtain ⟨z,hz⟩ := first_chart hp hr
  obtain ⟨V,inst,u,U,hU,hu⟩ := many_rounds hb hm hsign (by decide) hl hz
  have hs := length_price (4^(m+1))
  exact rich hp (last_pos _ (by decide : 0 < 1)) (factorial_room hl hb)
    (alphabet_room hl hm hb) (room_nat hb (by omega)) hU hu

theorem explicit_protocol (hb : startAt m ≤ b) (hr : (bitMatrix g).rank ≤ b^m) :
    Computes g (b^8500) := by
  have h₁ : 32 ≤ b := room_base hb
  have hp : 2 ≤ b := by omega
  have hmin : 32 ≤ b^1201 := h₁.trans (by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 1 ≤ 1201))
  have hm : m ≤ b := by
    have h₂ := (fixed_slots m).2.1
    have h₃ := length_price (4^(m+1))
    exact room_nat hb (by omega : m ≤ limit (4^(m+1)))
  apply Computes.weaken _ (cost_to_cap hp)
  apply Angle.rich_lists_protocol hmin (height_to_cap hp hm hr)
  intro l r
  exact Or.inl (explicit_rich hb ((rank_pullInputs g l r).trans hr))

end LogRank.Rounds
