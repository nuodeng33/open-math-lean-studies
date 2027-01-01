module

public import LogRank.SieveAngle

/-! A low-rank basis selected from the list controls the span of all column spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



open Module

theorem sum_rank {X : Type} {k : ℕ} (s : Finset X)
    (W : X → LogRank.Angle.Functions H) (h : ∀ i ∈ s, finrank ℝ (W i) ≤ k) :
    finrank ℝ (s.sup W : LogRank.Angle.Functions H) ≤ s.card*k := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sup_insert,card_insert_of_notMem hi,add_mul,one_mul,add_comm]
    have hx := h i (mem_insert_self _ _)
    have hy := ih (fun j hj => h j (mem_insert_of_mem hj))
    apply le_trans _ (Nat.add_le_add hx hy)
    exact (Nat.le_add_right _ _).trans (Submodule.finrank_sup_add_finrank_inf_eq _ _).le

theorem common_space {k : ℕ} (h : ∀ i, (A i).rank ≤ k) :
    ∃ W : LogRank.Angle.Functions H,
      finrank ℝ W ≤ listRank (fun i => flat (A i))*k ∧
      ∀ i, LinearMap.range (A i).mulVecLin ≤ W := by
  let f := fun i => flat (A i)
  obtain ⟨s,hs,hcard,hspan,_⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn ℝ (Set.range f)
  let space (x : H × I → ℝ) :=
    LinearMap.range (Matrix.of fun i j => x (i,j)).mulVecLin
  have hm (x) (hx : x ∈ s) : finrank ℝ (space x) ≤ k := by
    obtain ⟨i,rfl⟩ := hs hx
    exact (Matrix.finrank_range_mulVecLin (A i)).trans_le (h i)

  refine ⟨s.sup space,(sum_rank s space hm).trans_eq (congrArg (· * k) hcard),?_⟩
  intro i
  rw [Matrix.range_mulVecLin]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have ht : f i ∈ Submodule.span ℝ (s : Set (H × I → ℝ)) :=
    hspan.ge (Submodule.subset_span (Set.mem_range_self i))
  let L := LinearMap.funLeft ℝ ℝ (fun x : H => (x,j))
  have he : Submodule.span ℝ (s : Set (H × I → ℝ)) ≤ (s.sup space).comap L := by
    apply Submodule.span_le.mpr
    intro x hx
    have hx' : L x ∈ space x := by
      unfold space
      rw [Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    exact (Finset.le_sup (f := space) hx) hx'
  exact he ht

end LogRank.Sieve
