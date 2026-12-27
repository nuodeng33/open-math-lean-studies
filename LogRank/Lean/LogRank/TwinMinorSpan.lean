module

public import LogRank.TwinMinorExtend
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-! All coefficient rows are in a union of at most r+1 subspaces
of dimension at most 2k+1. One family of k coordinate directions
can be omitted depending on the subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {Y : Type} {r k : ℕ} {A : Matrix Y (Fin r) ℝ}

namespace TwinMinor

def axis (p : Fin r) (i : Fin r) : ℝ := if p = i then 1 else 0

/-- A missing index means elimination on the right cleared every
outside coordinate. A present index means elimination on the left
cleared every outside coordinate except possibly that one. -/
def free (W : TwinMinor A k) (t : Option (Fin r)) : Fin k ↪ Fin r :=
  t.elim W.left (fun _ => W.right)

def generators (W : TwinMinor A k) (t : Option (Fin r)) :
    Fin k ⊕ Option (Fin k) → (Fin r → ℝ) :=
  Sum.elim (A.row ∘ W.pick) (Option.elim · (t.elim 0 axis) (axis ∘ W.free t))

theorem decompose (W : TwinMinor A k) (y : Y) (a : Fin k → ℝ) :
    A.row y = (∑ i, a i • A.row (W.pick i)) +
      ∑ p, W.residual y a p • axis p := by
  funext j
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,axis,mul_ite,mul_one,
    mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,residual,Matrix.row_apply]
  ring

theorem row_of_supported (W : TwinMinor A k) (y : Y) (a : Fin k → ℝ) (t : Option (Fin r))
    (h : ∀ p, W.residual y a p ≠ 0 → p ∈ Set.range (W.free t) ∨ t = some p) :
    A.row y ∈ Submodule.span ℝ (Set.range (W.generators t)) := by
  rw [W.decompose y a]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i,rfl⟩)
  apply Submodule.sum_mem
  intro p _
  by_cases hz : W.residual y a p = 0
  · rw [hz,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  rcases h p hz with ⟨i,rfl⟩ | ht
  · exact ⟨.inr (some i),rfl⟩
  subst t
  exact ⟨.inr none,rfl⟩

theorem row_in_generators (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1))) (y : Y) :
    ∃ t : Option (Fin r), (∀ p, t = some p → W.Outside p) ∧
      A.row y ∈ Submodule.span ℝ (Set.range (W.generators t)) := by
  rcases W.exterior hn y with ⟨b,hb,he⟩ | ⟨p,hp,a,ha,he⟩
  · refine ⟨none,(fun _ h => by cases h),W.row_of_supported y b none ?_⟩
    intro q hq
    left
    change q ∈ Set.range W.left
    by_contra h
    exact hq (he q ⟨h,by rintro ⟨i,rfl⟩; exact hq (hb i)⟩)
  refine ⟨some p,fun q h => Option.some.inj h ▸ hp,W.row_of_supported y a (some p) ?_⟩
  intro q hq
  by_cases h : q ∈ Set.range W.right
  · exact Or.inl h
  right
  by_contra hn'
  exact hq (he q ⟨by rintro ⟨i,rfl⟩; exact hq (ha i),h⟩
    (fun eq => hn' (congrArg some eq.symm)))

/-- One fixed set of generators for the selected rows and all
pivot directions. At most one extra axis is needed for each y. -/
def shared (W : TwinMinor A k) : Set (Fin r → ℝ) :=
  Set.range (A.row ∘ W.pick) ∪ axis '' (Set.range W.left ∪ Set.range W.right)

theorem row_span (W : TwinMinor A k) (hn : ¬ Nonempty (TwinMinor A (k+1))) (y : Y) :
    ∃ t : Option (Fin r), (∀ p, t = some p → W.Outside p) ∧
      A.row y ∈ Submodule.span ℝ (W.shared ∪ axis '' {p | t = some p}) := by
  obtain ⟨t,ht,hrow⟩ := W.row_in_generators hn y
  refine ⟨t,ht,?_⟩
  have hs : Submodule.span ℝ (Set.range (W.generators t)) ≤
      Submodule.span ℝ (W.shared ∪ axis '' {p | t = some p}) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rcases i with i | (_ | i)
    · exact Submodule.subset_span (Or.inl (Or.inl ⟨i,rfl⟩))
    · cases t with
      | none => exact Submodule.zero_mem _
      | some p => exact Submodule.subset_span (Or.inr ⟨p,rfl,rfl⟩)
    apply Submodule.subset_span
    left
    right
    refine ⟨W.free t i,?_,rfl⟩
    cases t with
    | none => exact Or.inl (Set.mem_range_self _)
    | some _ => exact Or.inr (Set.mem_range_self _)
  exact hs hrow

theorem generators_rank (W : TwinMinor A k) (t : Option (Fin r)) :
    Module.finrank ℝ ↥(Submodule.span ℝ (Set.range (W.generators t))) ≤ 2*k+1 := by
  apply (finrank_range_le_card (R := ℝ) (W.generators t)).trans
  simp [two_mul,Nat.add_assoc]

end TwinMinor
end LogRank
