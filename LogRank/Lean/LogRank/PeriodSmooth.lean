module

public import LogRank.PeriodFiber
public import LogRank.SpreadSums

/-! Averages of shifted functions and testing with an arbitrary field of vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {B S : Finset G} {F : G → Matrix J J ℝ} {v : G → J → ℝ}

def smooth (B : Finset G) (F : G → Matrix J J ℝ) (x : G) :=
  mean B (fun a => F (x+a))

def read (S : Finset G) (v : G → J → ℝ) (F : G → Matrix J J ℝ) (x : G) :=
  avg S (fun y => response (F (y+x)) (v y))

omit [Fintype G] [Fintype J] in
theorem smooth_entry (B : Finset G) (F : G → Matrix J J ℝ) (x : G) (i j : J) :
    smooth B F x i j = avg B (fun a => F (x+a) i j) := mean_entry _ _ _ _

omit [Fintype G] in
theorem smooth_response (B : Finset G) (F : G → Matrix J J ℝ) (x : G) (u : J → ℝ) :
    response (smooth B F x) u = avg B (fun a => response (F (x+a)) u) :=
  mean_response _ _ _

omit [Fintype G] in
theorem smooth_read (S B : Finset G) (v : G → J → ℝ) (F : G → Matrix J J ℝ) (x : G) :
    read S v (smooth B F) x = avg B (fun a => read S v F (x+a)) := by
  simp only [read,smooth_response,add_assoc]
  rw [avg_comm]

omit [Fintype G] [Fintype J] in
theorem smooth_swap (B S : Finset G) (F : G → Matrix J J ℝ) :
    smooth B (smooth S F) = smooth S (smooth B F) := by
  funext y
  ext i j
  simp only [smooth_entry]
  rw [avg_comm]
  simp only [add_right_comm y]

omit [Fintype G] [Fintype J] in
theorem smooth_subtype (B : Finset G) (F : G → Matrix J J ℝ) (x : G) :
    mean univ (fun b : B => F (x+b.val)) = smooth B F x := by
  ext i j
  rw [mean_entry,smooth_entry,avg,avg,card_univ,Fintype.card_coe,← sum_coe_sort B (fun b => F (x+b) i j)]

def sampleAvg (F : G → Matrix J J ℝ) (z : A → G) (x : G) :=
  mean univ (fun i => F (x+z i))

omit [Fintype G] [Fintype J] in
theorem sample_eq {s : A → B} {z : A → G} {t : G}
    (he : ∀ i, t + (s i).val = z i) (F : G → Matrix J J ℝ) (x : G) :
    deviation (fun b : B => F ((x+t)+b.val)) s = sampleAvg F z x - smooth B F (x+t) := by
  rw [deviation,smooth_subtype]
  simp only [sampleAvg,add_assoc,he]

end LogRank.Periods
