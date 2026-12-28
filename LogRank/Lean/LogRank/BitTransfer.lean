module

public import LogRank.FairWord

/-! A step that averages out a row letter and exposes a column
letter can be applied after all other letters are processed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

def gap (T : Potential X Y) (P : I → X → ℝ) (Q : J → Y → ℝ) :=
  avg (fair I) (fun x => T (P x) (mix (fair J) Q)) -
    avg (fair J) (fun y => T (mix (fair I) P) (Q y))

variable {P : Bits (d+1) → X → ℝ} {Q : Bits (d+1) → Y → ℝ}

def prefixAt (P : Bits (d+1) → X → ℝ) (i : Bool) (x : Bits d) := P (Fin.cons i x)

def initials (P : Bits (d+1) → X → ℝ) (i : Bool) := mix (fair _) (prefixAt P i)

def suffixes (P : Bits (d+1) → X → ℝ) (x : Bits d) :=
  mix (fair Bool) (fun i => prefixAt P i x)

omit [Fintype X] in
theorem init_mix (P : Bits (d+1) → X → ℝ) :
    mix (fair _) (initials P) = mix (fair _) P := (mix_head _).symm

omit [Fintype X] in
theorem suff_mix (P : Bits (d+1) → X → ℝ) :
    mix (fair _) (suffixes P) = mix (fair _) P := (mix_tail _).symm

theorem init_mass (hp : ∀ x, Mass (P x)) (i) : Mass (initials P i) :=
  mass_mix (fair_mass _) (fun x => hp (Fin.cons i x))

theorem suff_mass (hp : ∀ x, Mass (P x)) (x) : Mass (suffixes P x) :=
  mass_mix (fair_mass _) (fun i => hp (Fin.cons i x))

omit [Fintype X] [Fintype Y] in
theorem gap_head (T : Potential X Y) (P : Bits (d+1) → X → ℝ) (Q : Bits (d+1) → Y → ℝ) :
    gap T P Q = avg (fair Bool) (fun i => gap T (prefixAt P i) (suffixes Q)) +
      avg (fair (Bits d)) (fun y => gap T (initials P) (fun j => prefixAt Q j y)) := by
  let U := mix (fair _) P
  let V := mix (fair _) Q
  have hx := avg_head (fun x => T (P x) V)
  have hy := avg_head (fun y => T U (Q y))
  simp only [gap,avg_minus,suff_mix,init_mix]
  rw [hx,hy,avg_swap (fair Bool) (fair (Bits d))
    (fun j y => T U (Q (Fin.cons j y)))]
  rw [avg_swap (fair Bool) (fair (Bits d))
    (fun i y => T (mix (fair _) (prefixAt P i)) (suffixes Q y))]
  unfold initials suffixes prefixAt U V
  ring

omit [Fintype X] [Fintype Y] in
theorem gap_zero (T : Potential X Y) (P : Bits 0 → X → ℝ) (Q : Bits 0 → Y → ℝ) :
    gap T P Q = 0 := by
  let x : Bits 0 := fun _ => false
  have hp : mix (fair _) P = P x := funext fun i => fair_zero _ _
  have hq : mix (fair _) Q = Q x := funext fun i => fair_zero _ _
  rw [gap,fair_zero _ x,fair_zero _ x,hp,hq,sub_self]

theorem gap_two (ht : Relative F n T) {P : Bool → X → ℝ} {Q : Bool → Y → ℝ}
    (hp : ∀ i, Mass (P i)) (hq : ∀ j, Mass (Q j)) :
    (pair F (P false) (Q true)+pair F (P true) (Q false) -
      pair F (P false) (Q false)-pair F (P true) (Q true))/4 ≤ gap T P Q := by
  have h := (le_max_left _ _).trans (ht.pay (fair Bool) P Q (fair_mass _) hp hq)
  simp only [mix_left,mix_right,avg_bit] at h
  simp only [gap,avg_bit]
  linarith

end LogRank.Saddle
