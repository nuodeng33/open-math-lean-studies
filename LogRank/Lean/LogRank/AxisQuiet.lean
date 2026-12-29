module

public import LogRank.AxisInfluence

/-! On all retained columns of a fixed axis, the exact real rank is at most sixty-four times one plus the excess. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Axis

open Finset Matrix Module Switchboard LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q a b c d h k m n r p : ℕ}

variable {f : X → Y → Bool} {g : Input s q X → B → Bool} {e : Query s q Y → B}
variable {x₀ : X} {R : Matrix (Input s q X) B ℝ}
variable [Fintype B]

def atIndex (g : Input s q X → B → Bool) (R : Matrix (Input s q X) B ℝ)
    (z : B) (j : Fin s) (p : Fin q → X) := (bitMatrix g - R) (j,p) z

def marked (x₀ : X) (g : Input s q X → B → Bool) (a : ℕ) (R : Matrix (Input s q X) B ℝ)
    (z : B) (j : Fin s) := significant x₀ a (atIndex g R z j)

theorem Split.card (h : Split g x₀ a R) (z : B) (j : Fin s) :
    (marked x₀ g a R z j).card ≤ fan a := by
  apply few
  · intro p
    have hu : |bitMatrix g (j,p) z| ≤ 1 := by rw [bitMatrix_apply];split_ifs <;> norm_num
    exact (abs_sub _ _).trans ((add_le_add hu (h.2.1 _ z)).trans_eq (add_comm _ _))
  intro i x p
  exact sub_eq_zero.mp (congrFun (h.2.2 z) ((j,p),i,x))

def feed (x₀ : X) (j : Fin s) (i : Fin q) (x : X) : Input s q X := (j,line x₀ i x)

omit [Fintype B] in
theorem mark {i : Fin q} {j : Fin s} {z : B} (x : X)
    (hh : linearRadius (target a) ≤ |atIndex g R z j (line x₀ i x) -
      atIndex g R z j (fun _ => x₀)|) :
    i ∈ marked x₀ g a R z j :=
  mem_filter.mpr ⟨mem_univ _,x,hh⟩

theorem Split.quiet [Fintype X] [Fintype Z] (h : Split g x₀ a R)
    (u : Z → B) (j : Fin s) (i : Fin q)
    (hi : ∀ z, i ∉ marked x₀ g a R (u z) j) :
    (bitMatrix fun x z => g (feed x₀ j i x) (u z)).rank ≤ target a := by
  refine rounded_axis (fun v z => g v (u z)) (R.submatrix id u)
    ((R.rank_submatrix_le _ _).trans h.1) (feed x₀ j i) (j,fun _ => x₀) ?_
  intro x z
  apply lt_of_not_ge
  intro hn
  exact hi z (mark x hn)

end LogRank.Axis
