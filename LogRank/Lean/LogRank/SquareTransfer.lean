module

public import LogRank.SquareWords

/-! The mixed difference is constant at all steps of this
transfer, although no actual cell need have that value. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

theorem shift_head_gap (ht : Relative F n T) {P : Bits (d+1) → X → ℝ}
    {Q : Bits (d+1) → Y → ℝ} (hp : ∀ x, Mass (P x)) (hq : ∀ y, Mass (Q y))
    (he : ∀ x y, pair F (P x) (Q y) = shifted a b u x y) (y : Bits d) :
    2*b*u ≤ gap T (initials P) (fun j => prefixAt Q j y) := by
  have hg := gap_two ht (init_mass hp) (Q := fun j => prefixAt Q j y)
    (fun j => hq (Fin.cons j y))
  simp only [initials,mix_left,prefixAt,he,shift_fair_pair] at hg
  norm_num [sign] at hg
  exact le_trans (by apply le_of_eq; ring) hg

theorem shift_tail_eq {P : Bits (d+1) → X → ℝ}
    {Q : Bits (d+1) → Y → ℝ} (he : ∀ x y, pair F (P x) (Q y) = shifted a b u x y)
    (i : Bool) (x y : Bits d) :
    pair F (prefixAt P i x) (suffixes Q y) = shifted (a+b) b u x y := by
  simp only [suffixes,mix_right,prefixAt,he,shift_step]

theorem shift_gap (ht : Relative F n T) (hp : ∀ x, Mass (P x)) (hq : ∀ y, Mass (Q y))
    (he : ∀ x y, pair F (P x) (Q y) = shifted a b u x y) :
    2*b*u*d ≤ gap T P Q := by
  induction d generalizing a with
  | zero => simp [gap_zero]
  | succ d ih =>
    have hl := avg_mono (fair_mass Bool) (fun i =>
      ih (P := prefixAt P i) (fun x => hp (Fin.cons i x)) (suff_mass hq) (shift_tail_eq he i))
    have hr := avg_mono (fair_mass (Bits d)) (shift_head_gap ht hp hq he)
    rw [avg_const (fair_mass _)] at hl hr
    rw [gap_head,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact add_le_add hl hr

theorem shift_upper (ht : Relative F n T) (hp : ∀ x, Mass (P x)) (hq : ∀ y, Mass (Q y))
    (he : ∀ x y, pair F (P x) (Q y) = shifted a b u x y) :
    gap T P Q ≤ 2*priceAt n (a+b*(u^2+d)) := by
  have h₁ (x) := (abs_le.mp (ht.bound _ _ (hp x) (mass_mix (fair_mass _) hq))).2
  have h₂ (y) := (abs_le.mp (ht.bound _ _ (mass_mix (fair_mass _) hp) (hq y))).1
  simp only [mix_right,mix_left,he,shift_fair,shift_fair_left] at h₁ h₂
  have hh := sub_le_sub (avg_mono (fair_mass _) h₁) (avg_mono (fair_mass _) h₂)
  rw [avg_const (fair_mass _),avg_const (fair_mass _)] at hh
  exact hh.trans_eq (by unfold priceAt; ring)

end LogRank.Saddle
