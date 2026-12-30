module

public import LogRank.TurnsHardStep
public import LogRank.TwinMinorCost

/-! Every index contributes a separate copy of the original column space.
A zero row and a zero column let us retain an identity minor at each level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y : Type} {N r : ℕ} {f : X → Y → Bool}

theorem indexed_rank [Fintype X] [Fintype Y] (N : ℕ) (f : X → Y → Bool) :
    (commMatrix (indexed N f)).rank ≤ N * (commMatrix f).rank := by
  obtain ⟨c,B,_,he⟩ := TwinMinor.basis_model f
  let I := Fin N × Fin (bitMatrix f).rank
  let L : Matrix (Fin N → Y) I ℝ := Matrix.of fun u i => B (u i.1) i.2
  let R : Matrix I (Fin N × X) ℝ := Matrix.of fun i p =>
    if i.1 = p.1 then bitMatrix f p.2 (c i.2) else 0
  have h : commMatrix (indexed N f) = L*R := by
    ext u p
    change bitMatrix f p.2 (u p.1) = _
    rw [he,Matrix.mul_apply,Fintype.sum_prod_type,sum_eq_single_of_mem p.1 (mem_univ _)]
    · simp only [L,R,of_apply,ite_true,bitMatrix_apply]
    intro i _ hi
    simp [R,hi]
  rw [h]
  exact (rank_mul_le_left L R).trans ((rank_le_card_width L).trans_eq (by simp [I,matrix_eq]))

structure PaddedIdentity (f : X → Y → Bool) (r : ℕ) : Prop where
  row : ∃ x, ∀ y, f x y = false
  col : ∃ y, ∀ x, f x y = false
  minor : ∃ (I : Type) (_ : Fintype I) (p : I → X) (q : I → Y),
    Fintype.card I = r ∧ ∀ i j, f (p i) (q j) = true ↔ i = j

theorem PaddedIdentity.rank [Fintype Y] (h : PaddedIdentity f r) :
    r ≤ (commMatrix f).rank := by
  obtain ⟨I,_,p,q,hi,he⟩ := h.minor
  have hh : (commMatrix f).submatrix p q = 1 := by
    ext i j
    simp only [Matrix.one_apply,submatrix_apply,commMatrix,he]
  have hr := rank_submatrix_le (commMatrix f) p q
  rwa [hh,rank_one,hi] at hr

theorem PaddedIdentity.step (h : PaddedIdentity f r) (hn : 0 < N) :
    PaddedIdentity (indexed N f) (N*r) := by
  obtain ⟨x,hx⟩ := h.row
  obtain ⟨y,hy⟩ := h.col
  obtain ⟨I,_,p,q,hi,he⟩ := h.minor
  let v (a : Fin N × I) := fun i => if i = a.1 then q a.2 else y
  let z (a : Fin N × I) := (a.1,p a.2)
  refine ⟨⟨fun _ => y,fun u => hy u.2⟩,⟨(⟨0,hn⟩,x),fun u => hx _⟩,
    Fin N × I,inferInstance,v,z,by rw [Fintype.card_prod,hi,Fintype.card_fin],?_⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases h : j = i
  · subst j
    simp [indexed,v,z,he,eq_comm]
  simp [indexed,v,z,h,Ne.symm h,hy]

end LogRank.Turns
