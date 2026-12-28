module

public import LogRank.WordPrice

/-! Averaging a word together with its opposite removes the
odd powers from the error estimate. -/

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

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

def reverseSigns (x : Bits d) : Bits d := fun i => !(x i)

theorem reflect (x y : Bits d) : hits x (reverseSigns y) = -hits x y := by
  unfold hits
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold reverseSigns
  cases y i <;> simp [sign]

theorem mirror (g : Bits d → ℝ) :
    avg (fair _) (fun y => g y + g (reverseSigns y)) = 2*avg (fair _) g := by
  rw [avg_plus,two_mul]
  have h : Function.Involutive (reverseSigns (d := d)) :=
    fun x => funext fun i => Bool.not_not _
  rw [uniform,uniform]
  exact congrArg (_ + ·) (Grid.avg_equiv (h.toPerm _) _ _ fun _ => rfl)

theorem sign_sum (x : Bits d) : (∑ i, sign (x i)^2) = d := by
  have he (i : Fin d) : sign (x i)^2 = 1 := by cases x i <;> norm_num [sign]
  simp [he]

theorem hits_second (x : Bits d) :
    avg (fair _) (fun y => hits x y ^2) = d := by
  have hh := SignTest.second (fun i => sign (x i)) univ
  simp only [sign_sum] at hh
  simp only [uniform,Signal.avg,hits_comm x]
  change (∑ y, SignTest.probe univ (fun i => sign (x i)) y ^ 2) / _ = _
  rw [hh]
  field_simp

theorem hits_fourth (x : Bits d) :
    avg (fair _) (fun y => hits x y ^4) ≤ 3*(d:ℝ)^2 := by
  have hh := SignTest.fourth (fun i => sign (x i)) univ
  simp only [sign_sum] at hh
  simp only [uniform,Signal.avg,hits_comm x]
  change (∑ y, SignTest.probe univ (fun i => sign (x i)) y ^ 4) / _ ≤ _
  rw [div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)

theorem table_reflect (m : ℕ) (x y : Bits (m^2)) :
    (-hits x y)*exampleTable m x y +
    (-hits x (reverseSigns y))*exampleTable m x (reverseSigns y) =
    (4*(m:ℝ)*weightOf m)*hits x y^2 := by
  simp only [exampleTable,Matrix.of_apply,shifted,reflect]
  ring

theorem test_row (m : ℕ) (x : Bits (m^2)) :
    avg (fair _) (fun y => (-hits x y)*exampleTable m x y) = 2*weightOf m*(m:ℝ)^3 := by
  have hh := mirror (fun y => (-hits x y)*exampleTable m x y)
  simp only [table_reflect,avg_scale,hits_second,Nat.cast_pow] at hh
  linarith

end LogRank.Saddle
