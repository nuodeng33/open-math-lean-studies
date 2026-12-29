module

public import LogRank.AxisRounding

/-! A selector with an arbitrary number of choices and a polynomial rank budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}


abbrev Input (s q : ℕ) (X : Type) := Fin s × (Fin q → X)
abbrev Query (s q : ℕ) (Y : Type) := (Fin s → Fin q) × Y

def bundle (s q : ℕ) (f : X → Y → Bool) (u : Input s q X) (v : Query s q Y) :=
  f (u.2 (v.1 u.1)) v.2

def Includes (f : X → Y → Bool) (g : Input s q X → B → Bool) (e : Query s q Y → B) :=
  ∀ u v, g u (e v) = bundle s q f u v

def piece (s q : ℕ) (f : X → Y → Bool) (a : Fin s × Fin q) :=
  let R := diagonal (fun u : Input s q X => if u.1 = a.1 then (1:ℝ) else 0)
  let C := diagonal (fun v : Query s q Y => if v.1 a.1 = a.2 then (1:ℝ) else 0)
  Matrix.of fun u v => R u u * bitMatrix f (u.2 a.2) v.2 * C v v

variable [Fintype X] [Fintype Y]

theorem rank_piece (s q : ℕ) (f : X → Y → Bool) (a : Fin s × Fin q) :
    (piece s q f a).rank ≤ (bitMatrix f).rank := by
  let R := diagonal (fun u : Input s q X => if u.1 = a.1 then (1:ℝ) else 0)
  let C := diagonal (fun v : Query s q Y => if v.1 a.1 = a.2 then (1:ℝ) else 0)
  let M := (bitMatrix f).submatrix (fun u : Input s q X => u.2 a.2) (Prod.snd : Query s q Y → Y)
  have he : piece s q f a = R * M * C := by
    ext i j
    simp [piece,R,C,M,mul_diagonal,diagonal_mul]
  rw [he]
  exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
    (rank_submatrix_le _ _ _))

theorem rank_bundle (s q : ℕ) (f : X → Y → Bool) :
    (bitMatrix (bundle s q f)).rank ≤ s*q*(bitMatrix f).rank := by
  have he : bitMatrix (bundle s q f) = ∑ i, piece s q f i := by
    ext u v
    rw [Matrix.sum_apply,Fintype.sum_prod_type]
    rw [sum_eq_single_of_mem u.1 (mem_univ _)]
    · simp [piece,bundle,mul_ite]
      rfl
    intro j _ hj
    simp [piece,Ne.symm hj]
  rw [he]
  simpa only [card_univ,Fintype.card_prod,Fintype.card_fin] using
    rank_total _ univ (rank_piece s q f)

omit [Fintype X] in
theorem rank_floor (hs : 0 < s) (hq : 0 < q) (f : X → Y → Bool) :
    (bitMatrix f).rank ≤ (bitMatrix (bundle s q f)).rank :=
  rank_pullInputs (bundle s q f) (fun x => (⟨0,hs⟩,fun _ => x))
    (fun y => (fun _ => ⟨0,hq⟩,y))

end LogRank.Axis
