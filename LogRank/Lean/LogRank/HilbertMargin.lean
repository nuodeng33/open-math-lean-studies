module

public import LogRank.GrothendieckCost

/-! A sign margin, with no restriction on the finite dimension,
gives a pair of positive scores with constant rectangle cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SignTest

open Finset LogRank.Positive
variable {X Y I J : Type} {f : X → Y → Bool} {Z : X → Y → ℝ}
    {r B : ℕ}

def Separates (f : X → Y → Bool) (B : ℕ) : Prop :=
  ∃ Z : X → Y → ℝ, Feasible Z ∧ ∀ x y, 1 ≤ B*(sign (f x y)*Z x y)

theorem Feasible.pull (h : Feasible Z) (l : I → X) (r : J → Y) :
    Feasible (fun i j => Z (l i) (r j)) := by
  obtain ⟨T,i,a,b,ha,hb,rfl⟩ := h
  exact ⟨T,i,a ∘ l,b ∘ r,fun j => ha _,fun j => hb _,rfl⟩

theorem Feasible.swap (h : Feasible Z) : Feasible (Function.swap Z) := by
  obtain ⟨T,i,a,b,ha,hb,rfl⟩ := h
  refine ⟨T,i,b,a,hb,ha,?_⟩
  funext x y
  exact sum_congr rfl fun j _ => mul_comm _ _

theorem Separates.pull (h : Separates f B) (l : I → X) (r : J → Y) :
    Separates (fun i j => f (l i) (r j)) B := by
  obtain ⟨Z,hz,he⟩ := h
  exact ⟨_,hz.pull l r,fun i j => he _ _⟩

theorem Separates.swap (h : Separates f B) : Separates (Function.swap f) B := by
  obtain ⟨Z,hz,he⟩ := h
  exact ⟨_,hz.swap,fun i j => he _ _⟩

def color (Z : X → Y → ℝ) (b : Bool) (x : X) (y : Y) :=
  1+sign b * Z x y / 128

theorem color_cost (h : Feasible Z) (b : Bool) : Cost (color Z b) ((2:ℝ)^2) := by
  rw [show (2:ℝ)^2 = 4 by norm_num]
  unfold color
  cases b
  · simpa [sign,sub_eq_add_neg,neg_div] using negative_cost h
  simpa [sign] using positive_cost h

theorem scores (h : Feasible Z) (he : ∀ x y, 1 ≤ B*(sign (f x y)*Z x y)) :
    Margin f (color Z) (64*B) := by
  intro x y
  let z := sign (f x y) * Z x y
  have hn : (1:ℝ) ≤ B*z := he x y
  have hl : 0 ≤ z := by
    by_contra! hy
    exact (show (1:ℝ) ≤ 0 from hn.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hy.le)).not_gt one_pos
  have hu : z ≤ 1 := by
    apply (le_abs_self _).trans
    unfold z
    rw [abs_mul,show |sign (f x y)| = 1 by cases f x y <;> simp [sign],one_mul]
    exact h.bounded _ _
  have hs : color Z (!(f x y)) x y = 1 - z/128 := by
    unfold z color
    cases f x y <;> simp [sign] <;> ring
  rw [hs]
  change 1 ≤ 1+z/128 ∧ _ ∧ _ ≤ _ * (1+z/128)
  push_cast
  exact ⟨by linarith,by linarith,by linarith⟩

def exponent (B r : ℕ) := 2*(64*B*(height r+1))+2

theorem Separates.extract [Fintype X] [Fintype Y] (h : Separates f B) (hB : 0 < B) (r : ℕ) :
    ∃ (S : Finset X) (T : Finset Y) (b : Bool),
      Fintype.card X * Fintype.card Y ≤ 2^(exponent B r)*(S.card*T.card) ∧
      r*misses f S T b ≤ S.card*T.card := by
  obtain ⟨Z,hz,he⟩ := h
  exact ((scores hz he).wins (by positivity) r).extract (color_cost hz)

end LogRank.SignTest
