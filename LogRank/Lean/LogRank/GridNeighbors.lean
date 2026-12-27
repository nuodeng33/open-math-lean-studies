module

public import LogRank.PackedCriterion

/-! A color that cannot nearly fill a large rectangle. For any
column set, bound the number of rows retaining almost all of it. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

def frac {I : Type} [Fintype I] (A : Finset I) := (A.card:ℝ) / Fintype.card I

theorem frac_range {I : Type} [Fintype I] (A : Finset I) :
    frac A ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold frac; positivity,div_le_one_of_le₀
    (by exact_mod_cast card_le_univ A) (by positivity)⟩

def scale (n : ℕ) := (2:ℝ)^(4*n)
def side (D n : ℕ) := 16*D*n
def keep (D : ℕ) : ℝ := 1 - (2*(D:ℝ))⁻¹

def DenseErrors (f : X → Y → Bool) (b : Bool) (D n : ℕ) : Prop :=
  ∀ A : Finset X, ∀ B : Finset Y, A.Nonempty → B.Nonempty →
    rate f b A B ≤ (2*(D:ℝ))⁻¹ → frac A * frac B ≤ (scale n)⁻¹ ^ 4

def neighbors (f : X → Y → Bool) (b : Bool) (x : X) (B : Finset Y) :=
  B.filter fun y => f x y = b

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem missed (f : X → Y → Bool) (b : Bool) (x : X) (B : Finset Y) :
    (∑ y ∈ B, SparsePhase.error f b x y) + (neighbors f b x B).card = (B.card:ℝ) := by
  have he (y : Y) : SparsePhase.error f b x y +
      (if f x y=b then (1:ℝ) else 0) = 1 := by
    rw [SparsePhase.entry]
    split <;> norm_num
  simp only [neighbors,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,
    ← sum_add_distrib,he,sum_const,nsmul_eq_mul,mul_one]

omit [Fintype X] [Nonempty X] in
theorem many_hits (A : Finset X) (B : Finset Y) (ha : A.Nonempty) (hb : B.Nonempty)
    (h : ∀ x ∈ A, keep D * frac B ≤ frac (neighbors f b x B)) :
    rate f b A B ≤ (2*(D:ℝ))⁻¹ := by
  have hh (x : X) (hx : x ∈ A) :
      (∑ y ∈ B, SparsePhase.error f b x y) ≤ (2*(D:ℝ))⁻¹ * B.card := by
    have hm := h x hx
    rw [frac,frac,← mul_div_assoc,div_le_div_iff_of_pos_right (by positivity),keep] at hm
    linarith only [hm,missed f b x B]
  have hs := sum_le_sum hh
  rw [SparsePhase.count,sum_const,nsmul_eq_mul] at hs
  have ha' : 0 < A.card := card_pos.mpr ha
  have hb' : 0 < B.card := card_pos.mpr hb
  rw [rate,div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

end LogRank.Grid
