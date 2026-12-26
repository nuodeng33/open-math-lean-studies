module

public import TensorFrontiers.TR19.Small.Residue

/-!
# Periodic families of exact ratios

For fixed shortest side at most eight, a rectangular remainder is left
after deleting complete groups of eight coordinates in each long mode.
Only this remainder is needed to test the extra arithmetic cases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

theorem arithmetic_xor (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h8 : a ≤ 8)
    (hh : applies a b c) : tau ![a,b,c] = 1 / Real.sqrt (count8 a b c : ℝ) := by
  have he := count8_eq h8 hbc
  have hp : 0 < count8 a b c := by rw [he]; exact score_pos (by omega) (by omega) (by omega)
  apply exact_of_bound (by omega) (by omega) (by omega) (by exact_mod_cast hp)
  · exact fun A h => residue_upper ha h8 hbc hab hh A h double_loss_general
  rw [he]
  exact realizes_score h8 hbc

/-- A sufficient list of residues, with no upper bound on b or c. -/
def regular (a r t : ℕ) : Prop :=
  a ≤ 4 ∨ r ≤ 1 ∨ 6 ≤ r ∨ 7 ≤ t ∨ (r = 2 ∧ t = 2) ∨
    (a ≤ 6 ∧ ((r = 2 ∧ 5 ≤ t) ∨ (r = 3 ∧ t = 6)))

private def test (a r t : ℕ) : Prop :=
  let j := t-r+1
  a ≤ 4 ∨ a*r ≤ score a r t ∨
    (t < 8 ∧ j < a ∧ t.choose j % 2 = 1 ∧ a*r ≤ score a r t + (a-j)) ∨
    (5 ≤ a ∧ r % 4 = 2 ∧ t = r)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem small {r t : ℕ} (ha : 2 ≤ a) (ha' : a ≤ 8)
    (hr : r < 8) (hrt : r ≤ t) (ht : t ≤ 8) (h : regular a r t) : test a r t := by
  have hl : ∀ i : Fin 9, ∀ j : Fin 8, ∀ k : Fin 9, 2 ≤ i.val → j.val ≤ k.val →
      regular i.val j.val k.val → test i.val j.val k.val := by
    unfold regular test
    decide +kernel
  exact hl ⟨a,by omega⟩ ⟨r,hr⟩ ⟨t,by omega⟩ ha hrt h

theorem periodic (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h8 : a ≤ 8)
    (h : regular a (b % 8) (min 8 (b % 8 + (c-b)))) :
    tau ![a,b,c] = 1 / Real.sqrt (score a b c : ℝ) := by
  rw [← count8_eq h8 hbc]
  apply arithmetic_xor ha hab hbc h8
  let t := min 8 (b % 8 + (c-b))
  have hle : b % 8 ≤ t := by unfold t; omega
  have lift (k : ℕ) (hk : a*(b%8) ≤ score a (b%8) t + k) :
      a*b ≤ count8 a b c + k := by
    rw [count8, Nat.add_assoc]
    refine le_trans ?_ (Nat.add_le_add_left hk (a*(b/8*8)))
    rw [← Nat.mul_add,Nat.mul_comm (b/8),Nat.div_add_mod]
  rcases small ha h8 (by omega) hle (min_le_left _ _) h with h₁ | h₂ | h₃ | h₄
  · exact Or.inl h₁
  · exact Or.inr (Or.inr (Or.inl (lift 0 h₂)))
  · obtain ⟨ht,hj,ho,hs⟩ := h₃
    have eq : t = b % 8 + (c-b) := by unfold t at *; omega
    have he : c-b+1 = t-b%8+1 := by omega
    apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
    simp only [he,show c%8 = t by omega]
    exact ⟨hj,ho,lift _ hs⟩
  apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
  unfold t at h₄
  omega

end TensorFrontiers.TR19.Small
