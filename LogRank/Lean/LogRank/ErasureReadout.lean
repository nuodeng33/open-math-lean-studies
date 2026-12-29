module

public import LogRank.ErasureThreshold
public import LogRank.ErasureMidpoint

/-! The same linear space may supply different real readouts per target. A common threshold vector is free. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open RealMenu StructureCompetition Module

variable [Fintype X] [Fintype Y] {E : Matrix X Y ℝ}

theorem by_spaces [Fintype I] (a : Y → I) (L : I → FreeIndex X d)
    (v : Y → X → ℝ) (t : X → ℝ) (hn : Fintype.card I ≤ 2^z)
    (hv : ∀ y, v y ∈ (L (a y)).val)
    (hs : ∀ x y, E x y = 0 → (f x y = true ↔ t x < v y x)) : Menu f E d z := by
  refine ⟨I,‹_›,hn,a,fun i => ?_⟩
  let M : Matrix X Y ℝ := Matrix.of fun x y => if a y = i then v y x else 0
  apply threshold_small (M := M) t
  · intro x y hy
    have hi : a y = i := by by_contra h; simp [mask,h] at hy
    have he : E x y = 0 := by simpa [mask,hi] using hy
    simpa [M,hi] using hs x y he
  rw [← finrank_span_range_col]
  apply le_trans _ (L i).property
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  by_cases h : a y = i
  · have he : M.col y = v y := by ext; simp [M,h]
    rw [he,← h]
    exact hv y
  have he : M.col y = 0 := by ext; simp [M,h]
  rw [he]
  exact Submodule.zero_mem _

theorem readout {g : X → Y → Bool} (he : ∀ x y, E x y = 0 → f x y = g x y)
    (hj : 0 < j) (hz : j ≤ 2^z)
    (h : freeMenuError (Function.swap g) d j < 1/2) : Menu f E d z := by
  obtain ⟨_,⟨T,hT,hc,rfl⟩,hlt⟩ :=
    exists_lt_of_csInf_lt (W_set_nonempty (freeStrategy X d) (targets (Function.swap g)) hj) h
  have choose_space (y : Y) : ∃ i : ↥T, y ∈ nearRows (Function.swap g) i.val (1/2) := by
    obtain ⟨i,hi,hh⟩ := Finset.exists_mem_eq_inf' hT
      (fun i => strategyErr (freeStrategy X d) i ((bitMatrix (Function.swap g)).row y))
    exact ⟨⟨i,hi⟩,(mem_nearRows _ _ _ _).mpr (hh.symm.trans_lt
      ((menuPointErr_le_menuErr _ (targets_compact _) T hT (row_target _ y)).trans_lt hlt))⟩
  choose a ha using choose_space
  choose v hv hx using fun y => nearRows_approx (Function.swap g) (a y).val _ y (ha y)
  refine by_spaces a Subtype.val v (fun _ => 1/2) (by rw [Fintype.card_coe];exact hc.trans hz) hv ?_
  intro x y hh
  rw [he x y hh]
  have hu : dist (bitMatrix (Function.swap g) y x) (v y x) < 1/2 :=
    (dist_le_pi_dist ((bitMatrix (Function.swap g)).row y) (v y) x).trans_lt (hx y)
  rw [bitMatrix_apply,Real.dist_eq] at hu
  change |(if g x y then (1:ℝ) else 0)-v y x| < 1/2 at hu
  rcases abs_lt.mp hu with ⟨hl,hr⟩
  cases hxy : g x y <;> simp [hxy] at hl hr ⊢ <;> linarith

end LogRank.Erasure
