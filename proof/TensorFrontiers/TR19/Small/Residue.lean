module

public import TensorFrontiers.TR19.Small.Unbounded

/-! A bounded arithmetic test which also applies to unbounded side lengths. -/

@[expose] public section
set_option autoImplicit false
open TensorFrontiers.TR19.Pencil

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

/-- The last rectangular block has fewer than eight rows. -/
def count8 (a b c : ℕ) : ℕ :=
  a * (b / 8 * 8) + score a (b % 8) (min 8 (b % 8 + (c - b)))

theorem count8_eq (ha : a ≤ 8) (hbc : b ≤ c) : count8 a b c = score a b c :=
  tiled_score (d := 8) ⟨3,rfl⟩ ha hbc

def applies (a b c : ℕ) : Prop :=
  let j := c - b + 1
  a ≤ 4 ∨ c ≤ 8 ∨ a*b ≤ count8 a b c ∨
    (j < a ∧ (c % 8).choose j % 2 = 1 ∧ a*b ≤ count8 a b c + (a-j)) ∨
    (5 ≤ a ∧ b % 4 = 2 ∧ b = c)

instance (a b c : ℕ) : Decidable (applies a b c) := by
  unfold applies
  infer_instance

private theorem shift_eight (n j : ℕ) (hj : j < 8) :
    (n+8).choose j % 2 = n.choose j % 2 := by
  induction n generalizing j with
  | zero => interval_cases j <;> decide
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      change (n+8).succ.choose j.succ % 2 = _
      rw [Nat.choose_succ_succ (n+8) j,Nat.choose_succ_succ n j,
        Nat.add_mod,Nat.add_mod (n.choose j),ih j (by omega),ih j.succ hj]

private theorem parity_eight (n j : ℕ) (hj : j < 8) :
    n.choose j % 2 = (n % 8).choose j % 2 := by
  have aux (k : ℕ) : (n % 8 + 8*k).choose j % 2 = (n % 8).choose j % 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, shift_eight _ _ hj, ih]
  simpa only [Nat.mod_add_div] using aux (n / 8)

private theorem square_score (ha : 5 ≤ a) (ha' : a ≤ 8) (hb : b % 4 = 2) :
    a * b ≤ count8 a b b + 2 * (a - 2) := by
  have residual : a * (b%8) ≤ score a (b%8) (b%8) + 2 * (a - 2) := by
    have hr : b%8 = 2 ∨ b%8 = 6 := by omega
    rcases hr with h|h <;> rw [h] <;> interval_cases a <;> decide +kernel
  rw [count8,Nat.sub_self,Nat.add_zero,min_eq_right (by omega),Nat.add_assoc]
  refine le_trans ?_ (Nat.add_le_add_left residual (a*(b/8*8)))
  rw [← Nat.mul_add,Nat.mul_comm (b/8),Nat.div_add_mod]

/-- Pair bounds on the first four slices, then double nullity on the tail. -/
theorem four_then_two {t : ℕ} {A : Table (4 + t) b b}
    (h : Feasible A) (hd : Diagonal A) (hb : b % 4 = 2)
    (ht : ∀ i : Fin (4+t), 4 ≤ i.val → matSq (A i) ≤ (b : ℝ) - 2) :
    mass A ≤ ((4+t : ℕ) : ℝ) * b - ((2 * (4+t-2) : ℕ) : ℝ) := by
  rw [mass,Fin.sum_univ_add,Fin.sum_univ_four]
  have h₀ := pair_loss_even h hd hb (Fin.castAdd t (0 : Fin 4)) (Fin.castAdd t (2 : Fin 4))
    (by change (2:Fin 4).val = (0:Fin 4).val + 2; decide)
  have h₁ := pair_loss_even h hd hb (Fin.castAdd t (1 : Fin 4)) (Fin.castAdd t (3 : Fin 4))
    (by change (3:Fin 4).val = (1:Fin 4).val + 2; decide)
  have h₂ : (∑ i : Fin t, matSq (A (Fin.natAdd 4 i))) ≤ (t : ℝ) * (b-2) := by
    calc
      _ ≤ ∑ _ : Fin t, ((b : ℝ)-2) :=
        Finset.sum_le_sum fun i _ => ht _ (Nat.le_add_right ..)
      _ = _ := by simp [mul_sub]
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  push_cast
  linarith only [h₀,h₁,h₂]

theorem residue_upper (ha : 2 ≤ a) (h8 : a ≤ 8) (hbc : b ≤ c) (hab : a ≤ b)
    (hh : applies a b c) (A : Table a b c) (h : Feasible A)
    (hbig : ∀ {u v : ℕ} {B : Table u v v}, Feasible B → Diagonal B → v % 4 = 2 →
      ∀ j : Fin u, j.val = 4 → matSq (B j) ≤ (v : ℝ) - 2) :
    mass A ≤ (count8 a b c : ℝ) := by
  obtain ⟨B,hB,he,hd⟩ := diagonalize h
  rw [← he]
  rcases hh with h₄ | h₈ | hfull | ⟨hj,hodd,hsize⟩ | ⟨h₅,hb,rfl⟩
  · rw [count8_eq h8 hbc, ← tiled_score (d := 4) ⟨2,rfl⟩ h₄ hbc]
    exact four_bound ha hab hbc h₄ B hB
  · rw [count8_eq h8 hbc]
    exact upper ha hab hbc h₈ B hB
  · exact (basic_cap hB).trans (by exact_mod_cast hfull)
  · let j : Fin a := ⟨c-b+1,hj⟩
    have ho : Odd (c.choose (b-1)) := by
      rw [Nat.odd_iff,Nat.choose_symm_of_eq_add (show c = (b-1) + (c-b+1) by omega),
        parity_eight _ _ (by omega)]
      exact hodd
    have ht := hopf_loss hB hd j (by omega) (by dsimp [j]; omega) ho
    apply (tail_cap hB hd j ht).trans
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hcap : mass B ≤ (a : ℝ)*b - ((2*(a-2) : ℕ) : ℝ) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ a by omega)
    have hf := hbig hB hd hb ⟨4,by omega⟩ rfl
    exact four_then_two hB hd hb (fun _ hi => (hd.sorted hi).trans hf)
  apply hcap.trans
  rw [sub_le_iff_le_add]
  exact_mod_cast square_score h₅ h8 hb

end TensorFrontiers.TR19.Small
