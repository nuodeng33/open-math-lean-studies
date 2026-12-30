module

public import LogRank.LayersExtend
public import LogRank.LayersDrop

/-! Peeling one support decreases both product dimensions by the ranks used on that support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype X]

def complete (f : X → Y → Bool) (d : ℕ) (a : ℝ) : Prop :=
  ∃ E O : Matrix X X ℝ, Halo.Joint f E O ∧
    E.rank ≤ finrank ℝ (degree f (d+1)) ∧ O.rank ≤ finrank ℝ (degree f d) ∧
    (∀ i, E i i ≤ a * O i i) ∧ ∀ i, 0 < O i i

variable [Fintype Y]

theorem stitch (h : Halo.Joint f E O)
    (hc : ∀ j, E.col j ∈ degree f (d+1)) (hu : ∀ j, O.col j ∈ degree f d)
    (he : ∀ i, E i i ≤ a * O i i)
    (hr : complete (fun i : {i // O i i ≤ 0} => f i.val) d a) :
    complete f d a := by
  let P : X → Prop := fun i => O i i ≤ 0
  obtain ⟨B,C,hj,hb,hc',hh,hp⟩ := hr
  have hz (i : X) (hi : P i) := zero_line h.right i hi
  have hz' (i : X) (hi : P i) : ∀ j, E i j = 0 := by
    apply zero_line h.left
    exact (he i).trans (by rw [hz i hi i, mul_zero])
  have hg : Halo.Joint f (E + pad P B) (O + pad P C) := by
    simpa only [one_smul] using combine h (pad_joint (f := f) P hj)
      (zero_le_one : (0:ℝ) ≤ 1) (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨_,_,hg,?_,?_,?_,?_⟩
  · exact (add_width E _).trans ((Nat.add_le_add_left ((pad_width P B).trans hb)
      E.rank).trans (drop_degree f (d+1) P E hc hz'))
  · exact (add_width O _).trans ((Nat.add_le_add_left ((pad_width P C).trans hc')
      O.rank).trans (drop_degree f d P O hu hz))
  · intro i
    rw [Matrix.add_apply,Matrix.add_apply,mul_add]
    apply add_le_add (he i)
    by_cases hi : P i
    · simpa only [pad,Matrix.of_apply,dite_true,hi] using hh ⟨i,hi⟩
    simp [pad,hi]
  intro i
  by_cases hi : P i
  · rw [Matrix.add_apply, hz i hi i,zero_add]
    simpa only [pad,Matrix.of_apply,dite_true,hi] using hp ⟨i,hi⟩
  simpa [pad,hi] using (lt_of_not_ge hi : 0 < O i i)

omit [Fintype X] [Fintype Y] in
theorem empty [IsEmpty X] (f : X → Y → Bool) (d : ℕ) (a : ℝ) : complete f d a := by
  have h : Halo.Joint f 0 0 := by
    convert joint_zero f using 1
    exact Subsingleton.elim _ _
  exact ⟨_,_,h,by simp,by simp, isEmptyElim, isEmptyElim⟩

end LogRank.Layers
