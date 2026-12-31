import MomentPathGram

noncomputable section
open Matrix
namespace MomentPath
variable {n q : ℕ}

variable {M A : Sq ℝ n} {z : Fin n → ℝ}

theorem at_dimension (h : M.PosDef) (g : (M*A).PosDef)
    (cyc : IsUnit (orbit A z n)) (k : ℕ) :
    (hankel (mu A (z ᵥ* M) z) n k).PosDef := by
  rw [gram h g,← conjTranspose_eq_transpose_of_trivial]
  exact (pos_power h g k).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit cyc)

theorem all_small (h : M.PosDef) (g : (M*A).PosDef) (cyc : IsUnit (orbit A z n))
    (k : ℕ) (hq : q ≤ n) : (hankel (mu A (z ᵥ* M) z) q k).PosDef := by
  rw [← principal _ k hq]
  exact (at_dimension h g cyc k).submatrix (Fin.castLE_injective hq)

theorem exact_rank (h : M.PosDef) (g : (M*A).PosDef) (cyc : IsUnit (orbit A z n))
    (q k : ℕ) : (hankel (mu A (z ᵥ* M) z) q k).rank = min q n := by
  rcases le_total q n with le|ge
  · rw [min_eq_left le]
    exact unit_rank (all_small h g cyc k le).isUnit
  refine le_antisymm (limit ..) ?_
  rw [min_eq_right ge]
  exact full_lower _ _ ge (at_dimension h g cyc k).isUnit

theorem read_all (h : M.PosDef) (g : (M*A).PosDef) (cyc : IsUnit (orbit A z n))
    (k : ℕ) (x : Fin n → ℝ) :
    orbit A z n *ᵥ ((hankel (mu A (z ᵥ* M) z) n k)⁻¹ *ᵥ (reads A (z ᵥ* M) n k *ᵥ x)) = x :=
  recover (at_dimension h g cyc k).isUnit x

end MomentPath
