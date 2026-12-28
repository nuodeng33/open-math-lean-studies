module

public import LogRank.TransportEnergy

/-! The first coefficient records the displacement of each
incoming center. Using just the mean curve drops that reward. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Polynomial
variable {n d k r : ℕ} {a b M : ℝ} {P : ℝ[X]}

variable {g : Curve r} {p q : Vec r} {L : Set (Vec r)} {σ : ℝ}

variable {I : Type} [Fintype I] {w : I → ℝ} {G : I → Curve r}

variable {P Q : I → Vec r}

theorem mean_energy (hw : Paths.Mass w) (G : I → Curve r) :
    energy (blend w G) ≤ avg w (fun i => energy (G i)) := by
  have he (j : ℕ) : level (blend w G) j ≤ avg w (fun i => level (G i) j) := by
    have hq (l : Fin r) :
        (coord (blend w G) j l)^2 ≤ avg w (fun i => (coord (G i) j l)^2) := by
      have ht := square_avg hw (fun i => coord (G i) j l) 0
      have hu : 0 ≤ avg w (fun i => (0 +
          (coord (G i) j l - avg w (fun i => coord (G i) j l)))^2) :=
        sum_nonneg fun _ _ => mul_nonneg (hw.1 _) (sq_nonneg _)
      rw [ht] at hu
      rw [blend_coeff]
      change avg w (fun i => coord (G i) j l) ^ 2 ≤ _
      linarith only [hu]
    unfold avg level
    simp only [mul_sum]
    rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset (Fin r)))]
    exact sum_le_sum fun i _ => hq i
  apply (sum_le_sum (s := range (top (blend w G)+1)) (fun j _ => he j)).trans
  unfold avg
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw.1 _)
  dsimp only
  rw [energy_eq (show top (G i) < top (G i)+top (blend w G)+1 by omega)]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => level_nonneg _ _)

def gain (w : I → ℝ) (P Q : I → Vec r) :=
  avg w (fun i => dot (P i) (Q i)) - dot (center w P) (center w Q)

theorem turn_profit (hw : Paths.Mass w) (ha : ∀ i, Accept L (P i) (G i))
    (Q : I → Vec r) (σ : ℝ) :
    avg w (fun i => value σ (Q i) (turn w G i)) =
      avg w (fun i => value σ (center w Q) (G i)) + σ * gain w P Q := by
  have ht : coord (blend w G) 0 = center w P := by
    rw [blend_coeff]
    exact congrArg (center w) (funext fun i => (ha i).1)
  have h₁ (i : I) : dot (coord (turn w G i) 1) (Q i) =
      dot (coord (blend w G) 1) (Q i) + (dot (P i) (Q i) - dot (center w P) (Q i)) := by
    unfold dot
    rw [← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [advance,(ha i).1,ht,add_mul,sub_mul]
  have hm (A : I → Curve r) (B : I → Vec r) :
      avg w (fun i => value σ (B i) (A i)) =
        σ * avg w (fun i => dot (coord (A i) 1) (B i)) - rate r * avg w (fun i => energy (A i)) := by
    unfold avg value
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hd : avg w (fun i => dot (coord (turn w G i) 1) (Q i)) =
      avg w (fun i => dot (coord (G i) 1) (center w Q)) + gain w P Q := by
    rw [gain,← dot_center,← blend_coeff,dot_center_right w _ Q,dot_center_right w (center w P) Q]
    unfold avg
    simp only [h₁,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [hm,hm G (fun _ => center w Q),hd,conserve hw]
  ring

end LogRank.Saddle
