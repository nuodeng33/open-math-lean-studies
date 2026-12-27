module

public import LogRank.WeightedEdge

/-! Add one rectangle vote, keeping the total positive cost, the
range of the scores, and the squared positive shortfall explicit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} {f : X → Y → Bool} {G : Bool → X → Y → ℝ}
    {h B n : ℕ} {a b M : ℝ}

def Tally (G : Bool → X → Y → ℝ) (n : ℕ) : Prop :=
  ∀ d, Cost (G d) n ∧ ∀ x y, 0 ≤ G d x y ∧ G d x y ≤ n

def addVote (G : Bool → X → Y → ℝ) (b : Bool) (S : Finset X) (T : Finset Y)
    (d : Bool) : X → Y → ℝ :=
  if d = b then G d + mask S T else G d

theorem Tally.next (h : Tally G n) (b : Bool) (S : Finset X) (T : Finset Y) :
    Tally (addVote G b S T) (n+1) := by
  intro d
  obtain ⟨hc,hr⟩ := h d
  unfold addVote
  rw [Nat.cast_add,Nat.cast_one]
  split
  · refine ⟨hc.add (cost_mask S T),fun x y => ?_⟩
    rw [Pi.add_apply,Pi.add_apply]
    have := hr x y
    rcases mask_range S T x y with h'|h' <;> rw [h'] <;> constructor <;> linarith
  exact ⟨hc.mono (by linarith),fun x y => ⟨(hr _ _).1,(hr _ _).2.trans (by linarith)⟩⟩

def residual (f : X → Y → Bool) (B h n : ℕ) (G : Bool → X → Y → ℝ)
    (x : X) (y : Y) : ℝ :=
  n - (2:ℝ)^h * (B*G (f x y) x y - (B+1)*G (!(f x y)) x y)

def shortfall (f : X → Y → Bool) (B h n : ℕ) (G : Bool → X → Y → ℝ)
    (x : X) (y : Y) : ℝ := max (residual f B h n G x y) 0

theorem Tally.short_bound (ht : Tally G n) (f : X → Y → Bool) (B h : ℕ) (x : X) (y : Y) :
    0 ≤ shortfall f B h n G x y ∧ shortfall f B h n G x y ≤ n * payment B h := by
  refine ⟨le_max_right _ _,max_le ?_ (mul_nonneg (Nat.cast_nonneg _) (payment_pos _ _).le)⟩
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) B) ((ht (f x y)).2 x y).1
  have hm := mul_le_mul_of_nonneg_left ((ht (!(f x y))).2 x y).2
    (show (0:ℝ) ≤ B+1 by positivity)
  have he := mul_le_mul_of_nonneg_left (sub_le_sub hp hm)
    (show (0:ℝ) ≤ 2^h by positivity)
  unfold residual payment
  linarith only [he]

theorem vote_change (G : Bool → X → Y → ℝ) (f : X → Y → Bool) (B h n : ℕ)
    (b : Bool) (S : Finset X) (T : Finset Y) (x : X) (y : Y) :
    residual f B h (n+1) (addVote G b S T) x y =
      residual f B h n G x y + (1-(2:ℝ)^h*vote B f b S T x y) := by
  cases b <;> cases he : f x y <;>
    simp [residual,addVote,vote,he] <;> ring

private theorem square_fall (h : |b| ≤ M) :
    (max (a+b) 0)^2 ≤ (max a 0)^2 + 2*(max a 0)*b + M^2 := by
  have ht : max (a+b) 0 ≤ max (max a 0+b) 0 :=
    max_le_max (add_le_add_left (le_max_left _ _) _) le_rfl
  apply (pow_le_pow_left₀ (le_max_right _ _) ht 2).trans
  have hn := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hn
  rcases le_total 0 (max a 0+b) with he | he
  · rw [max_eq_left he]
    nlinarith
  rw [max_eq_right he]
  nlinarith [sq_nonneg (max a 0+b)]

theorem loss_step (G : Bool → X → Y → ℝ) (f : X → Y → Bool) (B h n : ℕ)
    (b : Bool) (S : Finset X) (T : Finset Y) (x : X) (y : Y) :
    shortfall f B h (n+1) (addVote G b S T) x y ^ 2 ≤
      shortfall f B h n G x y ^ 2 +
      2*(shortfall f B h n G x y*(1-(2:ℝ)^h*vote B f b S T x y)) + payment B h ^ 2 := by
  unfold shortfall
  rw [vote_change,← mul_assoc 2]
  exact square_fall (step_size B h f b S T x y)

end LogRank.Positive
