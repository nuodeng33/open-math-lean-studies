module

public import SevenSectionFirst
public import SevenSectionPerturbed

@[expose] public section

/-! Sharpness for the actual square chart, including one common ordinary-coefficient neighborhood. -/
namespace Chapter10.WeakJacobian.Paper.SquareChart
open Filter Topology StructureCompetition.SevenMarks
noncomputable section
set_option maxHeartbeats 1100000

theorem full_seven (b : Bool) :
    ∃ F : Fin 7 → Marking, Function.Injective (Prod.fst ∘ F) ∧
      ∀ i j, i ≠ j → (Example.sample b).full (F i) (F j) := by
  cases b
  · exact ⟨fun i => selected (Example.sample false) (posR i),
      fun _ _ h => pos_injective (Option.some.inj h), full_chart⟩
  · obtain ⟨f,hf,hr⟩ := Example.roots true
    exact ⟨fun i => selected (Example.sample true) (f i),
      fun _ _ h => hf.injective (Option.some.inj h), fun i j ij =>
        Pert.full_chart (f i) (f j) (hr i) (hr j) (hf.injective.ne ij)⟩

theorem every_usable_pair_full (b : Bool) :
    (Example.sample b).members = (Example.sample b).curve.usable ∧
    (Example.sample b).partners = (Example.sample b).curve.pairs := by
  let d := Example.sample b
  obtain ⟨F,hinj,hfull⟩ := full_seven b
  have inc : Set.range F ⊆ d.members := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨F j,Or.inl (hfull i j hj.symm)⟩
  have cnt : (Set.range F).ncard = 7 := by
    rw [Set.ncard_range_of_injective (Function.Injective.of_comp hinj),Nat.card_fin]
  have eq : Set.range F = d.curve.usable :=
    Set.eq_of_subset_of_ncard_le (inc.trans d.members_sub)
      ((Example.exact_vertical b).1.trans cnt.symm).le
      (Curve.usable_finite (d.valid (Example.h b)))
  refine ⟨Set.Subset.antisymm d.members_sub (eq ▸ inc),Set.Subset.antisymm d.partners_sub ?_⟩
  intro S hS
  obtain ⟨m,n,ne,rfl⟩ := Set.ncard_eq_two.mp hS.2.1
  have hm := hS.1 (Set.mem_insert m {n})
  have hn := hS.1 (Set.mem_insert_of_mem m (Set.mem_singleton n))
  change m ∈ d.curve.usable at hm
  change n ∈ d.curve.usable at hn
  rw [← eq] at hm hn
  obtain ⟨i,rfl⟩ := hm
  obtain ⟨j,rfl⟩ := hn
  exact ⟨F i,F j,hfull i j (fun e => ne (congrArg F e)),rfl⟩

theorem all_regular_pairs (b : Bool) :
    let d := Example.sample b
    d.members.ncard = 7 ∧ d.partners.ncard = 21 ∧
    ∃ (p q : d.partners → Marking) (G : d.partners → AllRows → Source) (U : Set AllRows),
      IsOpen U ∧ rows44 d.Y ∈ U ∧
      ∀ i, i.val = {p i,q i} ∧ d.full (p i) (q i) ∧
        G i (rows44 d.Y) = centerPoint (p i) (q i) ∧
        ∀ y ∈ U, d.ambient (p i) (q i) (G i) y := by
  let d := Example.sample b
  have z := Example.exact_vertical b
  obtain ⟨hm,hp⟩ := every_usable_pair_full b
  refine ⟨(congrArg Set.ncard hm).trans z.1,(congrArg Set.ncard hp).trans z.2,?_⟩
  let : Fintype d.partners := (d.full_bounds (Example.h b)).2.2.2.2.1.fintype
  have picked (i : d.partners) : ∃ m n, d.full m n ∧ i.val = {m,n} := i.property
  choose p q h e using picked
  obtain ⟨G,U,op,mem,valid⟩ := simultaneous p q (Example.h b) h
  exact ⟨p,q,G,U,op,mem,fun i => ⟨e i,h i,valid i⟩⟩

#print axioms full_seven
#print axioms every_usable_pair_full
#print axioms all_regular_pairs
end
end Chapter10.WeakJacobian.Paper.SquareChart
