module

public import RankCompetition.TR05.JetCircuitSites
public import RankCompetition.TR05.JetCircuitDiagonals

/-!
The diagonal sums of a truncated product are detected by a single boundary row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

variable {x : ℕ → A} {y : ℕ → B} {W : Space A B}

theorem read_diag (hx : Distinct x s) (hy : Distinct y s) (i j : Fin s) :
    diag x y i.val (x 0,y j.val) = if j=i then 1 else 0 := by
  unfold diag
  simp only [Grid,Finset.sum_apply]
  rw [sum_eq_single_of_mem 0 (by simp)]
  · have he : y j.val = y i.val ↔ j=i := ⟨fun e => Fin.ext (hy _ j.isLt _ i.isLt e),
      fun e => by rw [e]⟩
    simp [unitCell,Pi.single_apply,he]
  intro k hk hn
  have hl := mem_range.mp hk
  have h : (x 0,y j.val) ≠ (x k,y (i.val-k)) :=
    fun e => hn (hx _ (by omega) _ (by omega) (congrArg Prod.fst e).symm)
  exact Pi.single_eq_of_ne h _

theorem diag_stock (hx : Distinct x s) (hy : Distinct y s)
    (hw : ∀ k < s, diag x y k ∈ W) : Stock W s (rect x y s s) := by
  let f (j : Fin s) := diag x y j.val
  have read (c : Fin s → ℝ) (p : Fin s) : Fintype.linearCombination ℝ f c (x 0,y p.val) = c p := by
    rw [Fintype.linearCombination_apply]
    simp only [Grid,Finset.sum_apply, Pi.smul_apply,smul_eq_mul,f,read_diag hx hy]
    simp
  have hi : LinearIndependent ℝ f := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mpr
    intro c c' h
    exact funext fun p => (read _ p).symm.trans ((congrFun h (x 0,y p.val)).trans (read _ p))
  refine ⟨Submodule.span ℝ (Set.range f),Submodule.span_le.mpr ?_,
    (finrank_span_eq_card hi).trans (Fintype.card_fin _),?_⟩
  · rintro _ ⟨p,rfl⟩;exact hw _ p.isLt
  have h : Submodule.span ℝ (Set.range f) ≤ onGrid (rect x y s s) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p,rfl⟩
    apply Submodule.sum_mem
    intro i hi
    have := mem_range.mp hi
    exact cell_on ⟨⟨i,by omega,rfl⟩,p.val-i,by omega,rfl⟩
  exact fun _ hg => h hg

variable [Fintype A] [Fintype B]
theorem one_stock {a : A} {b : B} (hw : unitCell a b ∈ W) :
    Stock W 1 (fun i j => i=a ∧ j=b) := by
  have h := rect_rank (W:=W) (x:=fun _ => a) (y:=fun _ => b) (k:=1) (l:=1)
    (fun _ _ _ _ _ => by omega) (fun _ _ _ _ _ => by omega) (fun _ _ _ _ => hw)
  exact h.relax (fun _ _ ⟨⟨_,_,he⟩,_,_,hf⟩ => ⟨he.symm,hf.symm⟩)

end Circuit

end RankCompetition.TR05.Jet
