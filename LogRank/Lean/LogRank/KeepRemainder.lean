module

public import LogRank.ChartRemainder

/-! Pass to one coordinate class in a candidate packing.
A bound on the quadratic part alone does not give a bound
on the full Jensen differences. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

open Corners
variable {x y : X}

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {f : X → Y → Bool} {b : Bool} {T : Potential X Y}

theorem select_part (c : I → Fin n) (A : Finset I) (h : n*k < A.card) :
    ∃ B ⊆ A, k < B.card ∧ ∀ i ∈ B, ∀ j ∈ B, c i = c j := by
  classical
  let S (j) := A.filter (fun i => c i=j)
  have he : A ⊆ univ.biUnion S := by
    intro i hi
    exact mem_biUnion.mpr ⟨c i,mem_univ _,mem_filter.mpr ⟨hi,rfl⟩⟩
  by_contra! hn
  have hb (j : Fin n) (_ : j ∈ univ) : (S j).card ≤ k := by
    by_contra! hs
    obtain ⟨i,hi,l,hl,hh⟩ := hn (S j) (filter_subset _ _) hs
    exact hh ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
  exact h.not_ge ((card_le_card he).trans
    ((card_biUnion_le_card_mul _ _ k hb).trans_eq (by simp)))

def Close (a : I → Vec r) (i j : I) :=
  ∀ h, |a i h-a j h| ≤ 3/resolution r

def Remains (f : X → Y → Bool) (b : Bool) (D : Chart (bitMatrix f))
    (E : Chart (bitMatrix (Function.swap f))) (t : ℝ) (k : ℕ) :=
  (∃ y, ∃ S : Finset X, k < S.card ∧ (∀ x ∈ S, f x y = b) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Close D.row i j ∧
      3*t/16 < rowGap D.remainder t i j y) ∨
  (∃ x, ∃ S : Finset Y, k < S.card ∧ (∀ y ∈ S, f x y = b) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Close E.row i j ∧
      t/4 < colGap D.remainder t x i j)

theorem Chart.keep {D : Chart (bitMatrix f)} (E : Chart (bitMatrix (Function.swap f)))
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : Far f b D.cost t (2^toll (bitMatrix f).rank * k)) :
    Remains f b D E t k := by
  rcases hp with ⟨y,S,hs,he,hg⟩|⟨x,S,hs,he,hg⟩
  · obtain ⟨c,hc⟩ := D.classes
    obtain ⟨B,hB,hk,hh⟩ := select_part c S hs
    refine .inl ⟨y,B,hk,fun i hi => he _ (hB hi),fun i hi j hj hn => ?_⟩
    obtain ⟨h₁,h₂⟩ := hc i j (hh i hi j hj)
    have hu := hg i (hB hi) j (hB hj) hn
    rw [row_split] at hu
    exact ⟨h₁,by linarith only [hu,h₂ _ ht]⟩
  obtain ⟨c,hc⟩ := E.classes
  rw [← swap_rank] at hs
  obtain ⟨B,hB,hk,hh⟩ := select_part c S hs
  refine .inr ⟨x,B,hk,fun i hi => he _ (hB hi),fun i hi j hj hn => ?_⟩
  have hu := hg i (hB hi) j (hB hj) hn
  rw [col_split] at hu
  exact ⟨(hc i j (hh i hi j hj)).1,hu⟩

end LogRank.Charts
