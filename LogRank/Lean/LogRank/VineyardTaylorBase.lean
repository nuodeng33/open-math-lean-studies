module

public import LogRank.SquareSlotLink

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

/-- Ordered homogeneous tensors with an unrestricted index. -/
abbrev Series (I : Type) := (n : ℕ) → Tape I n → ℝ

def value (D : ℕ) (F : Series I) (z : I → ℝ) : ℝ :=
  ∑ n ∈ range (D+1), ∑ w, F n w * ∏ i, z (w i)

def coeff₁ (G : Series I) (i : I) : ℝ := G 1 (fun _ => i)

namespace Taylor

def form (F : Tape I n → ℝ) (z : I → ℝ) : ℝ :=
  ∑ w, F w * ∏ i, z (w i)

def constant (F : Tape I 0 → ℝ) : Series I
  | 0 => F
  | _+1 => 0

def under (a : I → ℝ) (H : I → Series I) (n : ℕ) (w : Tape I n) :=
  ∑ i, -(a i) * H i n w

def step (a : I → ℝ) (H : I → Series I) : Series I
  | 0 => under a H 0
  | n+1 => (fun w => H (w 0) n (Match.tail w)) + under a H (n+1)

/-- Keep the first slot or contract it against the negative translation point. -/
def block (a : I → ℝ) : {m : ℕ} → (Tape I m → ℝ) → Series I
  | 0,F => constant F
  | _+1,F => step a (fun i => block a (fun w => F (Match.cons i w)))

def shift (D : ℕ) (a : I → ℝ) (F : Series I) : Series I :=
  fun n => ∑ m ∈ range (D+1), block a (F m) n

theorem block_zero {F : Tape I m → ℝ} (h : m < n) :
    block a F n = 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      funext w
      simp only [block,step,under,Pi.add_apply,ih (n := n) (by omega),
        ih (n := n+1) (by omega),Pi.zero_apply,mul_zero,sum_const_zero,add_zero]

theorem shift_zero (D : ℕ) (a : I → ℝ) (F : Series I) :
    ∀ n, D < n → shift D a F n = 0 := by
  intro n hn
  unfold shift
  refine sum_eq_zero fun m hm => block_zero ?_
  rw [mem_range] at hm
  omega

end Taylor

end LogRank.Vineyard
