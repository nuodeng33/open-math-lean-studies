module

public import LogRank.GroveTuples

/-! Keep all auxiliary coordinates as outputs at no extra Frobenius cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


def positions (H J : Type) : (m : ℕ) → Deck H J m ≃ Deck H Unit m × J
  | 0 => (Equiv.punitProd J).symm
  | m+1 =>
    ((Equiv.refl H).prodCongr (positions H J m)).trans
      (Equiv.prodAssoc H (Deck H Unit m) J).symm

omit [Fintype H] [Fintype J] in
theorem separate (x : X → H → ℝ) (i : ℕ → X) (v : J → ℝ) (m : ℕ)
    (a : Deck H Unit m) (j : J) :
    branch x i v m ((positions H J m).symm (a,j)) =
      branch x i (1 : Unit → ℝ) m a * v j := by
  induction m with
  | zero =>
    change v j = 1 * v j
    rw [one_mul]
  | succ m ih =>
    change H × Deck H Unit m at a
    obtain ⟨h,u⟩ := a
    change (x (i m)) h * branch x i v m ((positions H J m).symm (u,j)) =
      ((x (i m)) h * branch x i (1 : Unit → ℝ) m u) * v j
    rw [ih,mul_assoc]

def factors (Q : Matrix Z (Deck H J m) ℝ) : Matrix (Z × J) (Deck H Unit m) ℝ :=
  Matrix.of fun z a => Q z.1 ((positions H J m).symm (a,z.2))

theorem factors_mass (Q : Matrix Z (Deck H J m) ℝ) :
    Angle.mass (factors Q) = Angle.mass Q := by
  rw [Angle.mass_sum,Angle.mass_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [← Equiv.sum_comp (positions H J m).symm (fun b => (Q z b)^2),Fintype.sum_prod_type,
    sum_comm]
  rfl

end LogRank.Grove
