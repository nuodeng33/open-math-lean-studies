module

public import TensorFrontiers.TR19.Small.Sieve
public import TensorFrontiers.TR19.Small.Blocks
public import TensorFrontiers.TR19.Small.HopfLoss
public import TensorFrontiers.TR19.Small.PairLoss

/-! The upper bound for at most four slices in arbitrary rectangular dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.TR19.Pencil

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

/-- Pascal's rule propagates agreement of the first four parities between
rows zero and four to every pair of rows four steps apart. -/
private theorem parity_step (n j : ℕ) (hj : j < 4) :
    (n + 4).choose j % 2 = n.choose j % 2 := by
  induction n generalizing j with
  | zero => interval_cases j <;> decide
  | succ n ih =>
    cases j with
    | zero => simp
    | succ j =>
      change (n + 4).succ.choose j.succ % 2 = _
      rw [Nat.choose_succ_succ (n + 4) j, Nat.choose_succ_succ n j,
        Nat.add_mod, Nat.add_mod (n.choose j), ih j (by omega), ih j.succ hj]

private theorem parity_residue (n j : ℕ) (hj : j < 4) :
    n.choose j % 2 = (n % 4).choose j % 2 := by
  have aux (k : ℕ) : (n % 4 + 4 * k).choose j % 2 = (n % 4).choose j % 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, parity_step _ _ hj, ih]
  simpa only [Nat.mod_add_div] using aux (n / 4)

/-- A final rectangle needs either the dimension bound, one Hopf obstruction,
or the alternating pencil estimate for a square of side two modulo four. -/
private def residual_cases (a r t : ℕ) : Prop :=
  a * r ≤ score a r t ∨
  (t < 4 ∧ ∃ j : Fin a, t + 1 = r + j.val ∧ t.choose j.val % 2 = 1 ∧
    a * r ≤ score a r t + (a - j.val)) ∨
  (r = 2 ∧ t = 2 ∧ 3 ≤ a ∧ a * r ≤ score a r t + 2 * (a - 2))

private theorem residual_test (ha : 2 ≤ a) (h4 : a ≤ 4) {r t : ℕ}
    (hr : r < 4) (hrt : r ≤ t) (ht : t ≤ 4) : residual_cases a r t := by
  have check : ∀ i : Fin 5, ∀ k : Fin 4, ∀ l : Fin 5, 2 ≤ i.val → k.val ≤ l.val →
      residual_cases i.val k.val l.val := by
    unfold residual_cases
    decide +kernel
  exact check ⟨a,by omega⟩ ⟨r,hr⟩ ⟨t,by omega⟩ ha hrt

private theorem square_loss {A : Table a b b} (h : Feasible A) (hd : Diagonal A)
    (hb : b % 4 = 2) (ha : 3 ≤ a) (h4 : a ≤ 4) :
    mass A ≤ (a : ℝ) * b - ((2 * (a - 2) : ℕ) : ℝ) := by
  rcases show a = 3 ∨ a = 4 by omega with rfl | rfl
  · have h02 := pair_loss_even h hd hb 0 2 (by decide)
    have h1 := axis_cap h 1
    rw [mass, Fin.sum_univ_three]
    norm_num at h02 h1 ⊢
    linarith only [h02,h1]
  have h02 := pair_loss_even h hd hb 0 2 (by decide)
  have h13 := pair_loss_even h hd hb 1 3 (by decide)
  rw [mass, Fin.sum_univ_four]
  norm_num at h02 h13 ⊢
  linarith only [h02,h13]

/-- Quaternionic blocks and a final rectangle give the sharp mass bound
without an upper bound on either of the last two dimensions. -/
theorem four_bound (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (h4 : a ≤ 4)
    (A : Table a b c) (h : Feasible A) : mass A ≤ (tiled 4 a b c : ℝ) := by
  let t := min 4 (b % 4 + (c - b))
  have ht : b % 4 ≤ t := by unfold t; omega
  have htop : t ≤ 4 := min_le_left _ _
  have lift (k : ℕ) (hk : a * (b % 4) ≤ score a (b % 4) t + k) :
      a * b ≤ tiled 4 a b c + k := by
    rw [tiled, Nat.add_assoc]
    calc
      _ = a * (b / 4 * 4) + a * (b % 4) := by
        rw [← Nat.mul_add, Nat.mul_comm (b / 4), Nat.div_add_mod]
      _ ≤ _ := Nat.add_le_add_left hk _
  obtain ⟨B,hB,he,hd⟩ := diagonalize h
  rw [← he]
  rcases residual_test ha h4 (by omega) ht htop with
    hfull | ⟨hsmall,j,hj,hodd,hsize⟩ | ⟨hr,htwo,h3,hsize⟩
  · have hs := lift 0 (by rwa [Nat.add_zero])
    rw [Nat.add_zero] at hs
    exact (basic_cap hB).trans (by exact_mod_cast hs)
  · have heq : t = b % 4 + (c - b) := by unfold t at *; omega
    have hc : c = (b - 1) + j.val := by omega
    have hparity : Odd (c.choose (b - 1)) := by
      rw [Nat.odd_iff, Nat.choose_symm_of_eq_add hc, parity_residue _ _ (by omega),
        show c % 4 = t by omega]
      exact hodd
    have hg := hopf_loss hB hd j (by omega) (by omega) hparity
    apply (tail_cap hB hd j hg).trans
    rw [sub_le_iff_le_add]
    exact_mod_cast lift _ hsize
  have heq : c = b := by unfold t at htwo; omega
  subst c
  apply (square_loss hB hd hr h3 h4).trans
  rw [sub_le_iff_le_add]
  exact_mod_cast lift _ hsize

end TensorFrontiers.TR19.Small
