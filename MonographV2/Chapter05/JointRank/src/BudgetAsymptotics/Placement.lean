module

public import BudgetAsymptotics.Room

@[expose] public section

namespace MultiplicationBudget.BudgetAsymptotics.Segment
open Filter SecondTerm
open scoped Topology
noncomputable section


def q (m : ℕ) : ℕ := 2 ^ tail m
def rows (m : ℕ) := q m ^ 3
def β (m : ℕ) (i : Fin 8) := capacity m i / q m
def A₀ (m : ℕ) (i : Fin 8) := (table i).width 0 * M₀ m i
def maxInitial (i : Fin 8) := (Finset.range (u i)).sup (initial i)
def W (m : ℕ) (i : Fin 8) :=
  max (maxInitial i * M₀ m i) (n₇ m i) +
    ∑ z ∈ Finset.range (depth m - 6), stepWidth (n₇ m i) (A m i) z

/-- Integer ceiling of x/d for positive d, including x = 0. -/
def up (x d : ℕ) := (x+(d-1))/d

theorem up_bounds (x d : ℕ) (hd : 0 < d) :
    x ≤ d * up x d ∧ d * up x d < x + d := by
  have h := Nat.div_add_mod (x+(d-1)) d
  have h' := Nat.mod_lt (x+(d-1)) hd
  unfold up
  omega

/-- Integer formulas from segment_transfer.py. -/
def rowLength (m : ℕ) (i : Fin 8) :=
  repeats m i * up (actual m i) (rows m * repeats m i ^ 2) + W m i
def H (m : ℕ) (i : Fin 8) := repeats m i * rowLength m i
def R (m : ℕ) (i : Fin 8) :=
  free m i + rows m * H m i + A₀ m i * up (4 * β m i) (A₀ m i)

theorem q_cast (m : ℕ) : (q m:ℝ) = grid m := by simp [q,grid]

theorem q_pos (m : ℕ) : 0 < q m := by unfold q; positivity

variable {m : ℕ} {i : Fin 8}

theorem Room.beta_mul (h : Room m i) : β m i * q m = capacity m i := by
  have e : depth m - 6 = depth m - 6 - tail m + tail m := by
    have := h.depth_lower
    omega
  have he : capacity m i = ((table i).cap * M₀ m i * 2^(depth m - 6 - tail m)) * q m := by
    unfold capacity q
    conv_lhs => rw [e,pow_add]
    ring
  rw [β,Nat.div_eq_of_eq_mul_left (q_pos m) he,← he]

theorem Room.starting (h : Room m i) :
    0 < repeats m i ∧ 0 < M₀ m i ∧ A₀ m i ≤ A m i ∧ 0 < A₀ m i := by
  have hp := h.width_pos
  have h₁ := (first_bounds h.phase_large h.selected h.size_large).1
  have h₂ := (width_capacity h.phase_large h.selected).2
  have h₀ : 0 < repeats m i := Nat.pos_of_mul_pos_left hp
  have hp' : 0 < M₀ m i := Nat.pos_of_mul_pos_left (hp.trans_le h₁)
  refine ⟨h₀,hp',?_,Nat.mul_pos (profile_width i 0).1 hp'⟩
  exact (Nat.mul_le_mul_right _ (profile_width i 0).2.1).trans h₂

theorem Room.row_size (h : Room m i) :
    actual m i ≤ rows m * H m i ∧
    rows m * H m i ≤ actual m i + rows m * repeats m i * (W m i + repeats m i) := by
  have hg : 0 < rows m := pow_pos (q_pos m) _
  have hr := h.starting.1
  have hu := up_bounds (actual m i) (rows m * repeats m i ^ 2) (by positivity)
  rw [H,rowLength]
  constructor
  · linarith only [hu.1, Nat.zero_le (rows m * repeats m i * W m i)]
  · linarith only [hu.2]

theorem Room.R_bounds (h : Room m i) :
    B m i ≤ R m i ∧ R m i ≤ B m i + rows m * repeats m i * (W m i + repeats m i)
      + 4 * β m i + A₀ m i := by
  obtain ⟨ha,hb⟩ := h.row_size
  obtain ⟨hc,hd⟩ := up_bounds (4 * β m i) (A₀ m i) h.starting.2.2.2
  rw [R,B]
  omega

end
end MultiplicationBudget.BudgetAsymptotics.Segment
