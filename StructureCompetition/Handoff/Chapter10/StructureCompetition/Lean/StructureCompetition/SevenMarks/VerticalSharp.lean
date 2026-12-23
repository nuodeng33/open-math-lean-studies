module

public import StructureCompetition.SevenMarks.Count
public import StructureCompetition.SevenMarks.Simple
public import StructureCompetition.SevenMarks.Sharp

/-! SEVEN-MARK-MAX §§1–2. Sharpness for the vertical-kernel test, before testing the full target differential. -/
@[expose] public section
namespace StructureCompetition.SevenMarks.Example
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

theorem simple_of_seven {P : ℝ[X]} (nz : P ≠ 0) (d : P.natDegree ≤ 7)
    {f : Fin 7 → ℝ} (inj : Function.Injective f) (roots : ∀ i, P.IsRoot (f i)) (j : Fin 7) :
    eval (f j) (derivative P) ≠ 0 := by
  intro vanish
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr (roots j)
  have qn : q ≠ 0 := fun hq => nz (by rw [eq,hq,mul_zero])
  have small : q.natDegree ≤ 6 := by
    rw [eq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C] at d
    omega
  have qr (i : Fin 7) : q.IsRoot (f i) := by
    by_cases h : i = j
    · subst i
      simpa [IsRoot,eq,derivative_mul] using vanish
    have er := roots i
    rw [IsRoot,eq,eval_mul,eval_sub,eval_X,eval_C] at er
    exact (mul_eq_zero.mp er).resolve_left (sub_ne_zero.mpr (inj.ne h))
  have s : Set.range f ⊆ (q.roots.toFinset : Set ℝ) := by
    rintro _ ⟨i,rfl⟩
    exact Multiset.mem_toFinset.mpr ((mem_roots qn).mpr (qr i))
  have le := Set.ncard_le_ncard s (Finset.finite_toSet _)
  rw [Set.ncard_range_of_injective inj,Nat.card_fin,Set.ncard_coe_finset] at le
  have := (le.trans q.roots.toFinset_card_le).trans (card_roots' q)
  omega

theorem usable_seven (b : Bool) :
    ∃ F : Fin 7 → Marking, Function.Injective (Prod.fst ∘ F) ∧
      ∀ i, F i ∈ (sample b).curve.usable := by
  let d := sample b
  let y := d.curve
  have ok := d.valid (h b)
  obtain ⟨f,hf,fr⟩ := roots b
  have rr (i : Fin 7) : y.rA.IsRoot (f i) := by
    rw [IsRoot,(identity b (f i)).1,fr,mul_zero]
  let z := fun i => recover (y.atRow (f i)) (left y.axes (y.atRow (f i)) / y.atRow (f i) 1)
  refine ⟨fun i => (some (f i),z i),fun _ _ h => hf.injective (Option.some.inj h),?_⟩
  intro i
  have hp : 0 < y.atRow (f i) 0 := by simp [y,d,row_eq,pos]
  have ha : y.atRow (f i) 1 ≠ 0 := by simp [y,d,row_eq,guard b _ (fr i)]
  have test := rr i
  rw [IsRoot,(y.tests (f i)).1] at test
  have sq : y.atRow (f i) = Q y.axes (z i) :=
    recover_left ok.1 hp ha test (identity b _).2
  have simple := simple_of_seven (test_ne b) (Curve.degrees ok).1 hf.injective rr i
  exact ⟨⟨sq,Or.inl (Real.sqrt_pos.mpr hp)⟩,Curve.regular_simple ok sq ha simple⟩

theorem exact_vertical (b : Bool) :
    (sample b).curve.usable.ncard = 7 ∧ (sample b).curve.pairs.ncard = 21 := by
  obtain ⟨F,inj,mem⟩ := usable_seven b
  let y := (sample b).curve
  have ok := (sample b).valid (h b)
  have im : Set.range F ⊆ y.usable := Set.range_subset_iff.mpr mem
  have cnt : (Set.range F).ncard = 7 := by
    rw [Set.ncard_range_of_injective (Function.Injective.of_comp inj),Nat.card_fin]
  have eq := Set.eq_of_subset_of_ncard_le im ((Curve.usable_bound ok).trans_eq cnt.symm)
    (Curve.usable_finite ok)
  have sep : Set.InjOn Prod.fst y.usable := by
    rw [←eq]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ e
    exact congrArg F (inj e)
  have pairs : y.pairs = {S ⊆ y.usable | S.ncard = 2} := by
    ext S
    exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,sep.mono e.1⟩⟩
  have card : y.usable.ncard = 7 := eq ▸ cnt
  refine ⟨card,?_⟩
  change y.pairs.ncard = 21
  rw [pairs,Set.ncard_powerset_ncard (Curve.usable_finite ok) 2,card]
  decide

end
end StructureCompetition.SevenMarks.Example
