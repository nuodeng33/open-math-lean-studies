module

public import LogRank.DirectionObstruction

/-! The constant coefficient of a curve leaves a definite
quadratic contribution when averaging. Retain it explicitly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

variable [Fintype I] {w : I → ℝ} {P Q : I → Vec r} {G : I → Curve r} {s : ℝ}

def size (p : Vec r) := ∑ j, (p j)^2
def variance (w : I → ℝ) (P : I → Vec r) :=
  avg w (fun i => size (P i)) - size (center w P)

theorem level_loss (hw : Mass w) (G : I → Curve r) (j : ℕ) :
    level (blend w G) j ≤ avg w (fun i => level (G i) j) := by
  have he (l : Fin r) := square_avg hw (fun i => coord (G i) j l) 0
  unfold level
  rw [avg_sum]
  refine sum_le_sum fun l _ => ?_
  rw [blend_coeff]
  have hh := avg_nn hw (s := fun i => (0 +
    (coord (G i) j l - avg w (fun k => coord (G k) j l)))^2) (fun _ => sq_nonneg _)
  rw [he] at hh
  change (avg w (fun i => coord (G i) j l))^2 ≤ _
  linarith only [hh]

theorem variance_nonneg (hw : Mass w) (P : I → Vec r) : 0 ≤ variance w P := by
  have hh := level_loss hw (fun i => flat (P i)) 0
  unfold level at hh
  rw [blend_coeff] at hh
  have he (i) : coord (flat (P i)) 0 = P i := funext fun _ => Polynomial.coeff_C_zero
  simp only [he] at hh
  exact sub_nonneg.mpr hh

theorem energy_lost (hw : Mass w) (ha : ∀ i, Accept L (P i) (G i)) :
    energy (blend w G) + variance w P ≤ avg w (fun i => energy (G i)) := by
  let d := top (blend w G)+univ.sup (fun i => top (G i))
  have ht i : top (G i) ≤ d := (le_sup (s := univ)
    (f := fun i => top (G i)) (mem_univ i)).trans (Nat.le_add_left _ _)
  rw [← padding _ (show top (blend w G) ≤ d from Nat.le_add_right _ _)]
  have hv (i) : energy (G i) = ∑ j ∈ range (d+1), level (G i) j := (padding _ (ht i)).symm
  simp only [hv]
  have heq : avg w (fun i => ∑ j ∈ range (d+1), level (G i) j) =
      ∑ j ∈ range (d+1), avg w (fun i => level (G i) j) := by
    simp only [avg,mul_sum]
    rw [sum_comm]
  rw [heq,sum_range_succ',sum_range_succ' (fun j => avg w (fun i => level (G i) j))]
  have he : level (blend w G) 0 = size (center w P) := by
    unfold level size
    rw [blend_coeff]
    simp only [fun i => (ha i).1]
  have hh i : level (G i) 0 = size (P i) := by rw [level,(ha i).1];rfl
  simp only [hh,he,variance]
  linarith only [sum_le_sum (s := range d) fun j _ => level_loss hw G (j+1)]

end LogRank.Corners
