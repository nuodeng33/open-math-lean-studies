import LiftWitnessReduced

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

variable {K C : Type*} [AddCommGroup K] (p : Input H K C)

noncomputable def compare : (Table H ⧸ p.restrict.range) →+ (ℕ → H 0 ⧸ p.allowed) :=
  QuotientAddGroup.lift p.restrict.range (observe p.allowed) (by
    rintro _ ⟨z,rfl⟩
    exact (support p _).mpr ⟨z,rfl⟩)

theorem compare_mk (x : Table H) :
    compare p (QuotientAddGroup.mk' p.restrict.range x) = observe p.allowed x := rfl

theorem compare_bijective : Function.Bijective (compare p) := by
  constructor
  · intro b c he
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective p.restrict.range b
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective p.restrict.range c
    rw [compare_mk,compare_mk,subtract] at he
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr he
  · intro a
    obtain ⟨x,hx⟩ := all_quotients p.allowed a
    exact ⟨QuotientAddGroup.mk' _ x,hx⟩

noncomputable def complete :
    (Table H ⧸ p.restrict.range) ≃+ (ℕ → H 0 ⧸ p.allowed) :=
  AddEquiv.ofBijective _ (compare_bijective p)

theorem coordinate (x : Table H) (i : ℕ) :
    complete p (QuotientAddGroup.mk' p.restrict.range x) i =
      QuotientAddGroup.mk' p.allowed (x.val (i+2) 0 (i+1)) := rfl

end LiftWitness
