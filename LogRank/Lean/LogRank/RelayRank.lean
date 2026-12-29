module

public import LogRank.RelayFirst

/-! The additional labels at different positions increase the ordinary rank by at most the product of the two arities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


def sector (t q : ℕ) (f : X → Y → Bool) (a : Fin t × Fin q) :
    Matrix (Picks t q Y) (Input t q X) ℝ :=
  Matrix.of fun p x =>
    (if (p a.1).1 = a.2 then (1:ℝ) else 0) * bitMatrix f (x.2 a.2) (p a.1).2 *
    (if x.1 = a.1 then 1 else 0)

variable [Fintype X] [Fintype Y]

theorem sector_rank (t q : ℕ) (f : X → Y → Bool) (a : Fin t × Fin q) :
    (sector t q f a).rank ≤ (bitMatrix f).rank := by
  let R := diagonal (fun u : Picks t q Y => if (u a.1).1 = a.2 then (1:ℝ) else 0)
  let C := diagonal (fun v : Input t q X => if v.1 = a.1 then (1:ℝ) else 0)
  let N := (bitMatrix f)ᵀ.submatrix (fun u : Picks t q Y => (u a.1).2)
    (fun v : Input t q X => v.2 a.2)
  have he : sector t q f a = R * N * C := by
    ext i j
    simp only [sector,of_apply,R,C,N,mul_diagonal,diagonal_mul,submatrix_apply,transpose_apply]
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    ((rank_submatrix_le _ _ _).trans_eq (rank_transpose _)))

theorem upper (t q : ℕ) (f : X → Y → Bool) :
    (commMatrix (table t q f)).rank ≤ t*q*(commMatrix f).rank := by
  have he : bitMatrix (table t q f) = ∑ i, sector t q f i := by
    ext p x
    rw [Matrix.sum_apply,Fintype.sum_prod_type,sum_eq_single_of_mem x.1 (mem_univ _)]
    · rw [sum_eq_single_of_mem (p x.1).1 (mem_univ _)]
      · simp [sector,table]
        rfl
      intro k _ hk
      simp [sector,Ne.symm hk]
    intro j _ hj
    simp [sector,Ne.symm hj]
  rw [show commMatrix (table t q f) = bitMatrix (table t q f) from rfl,he,show commMatrix f = bitMatrix f from rfl]
  simpa only [Fintype.card_prod,Fintype.card_fin,card_univ] using
    Switchboard.rank_total _ univ (sector_rank t q f)

theorem lower (ht : 0 < t) (hq : 0 < q) (f : X → Y → Bool) :
    (commMatrix f).rank ≤ (commMatrix (table t q f)).rank :=
  (swap_rank f).ge.trans (rank_pullInputs (table t q f)
    (fun y _ => (⟨0,hq⟩,y)) (fun x => (⟨0,ht⟩,fun _ => x)))

end LogRank.Relay
