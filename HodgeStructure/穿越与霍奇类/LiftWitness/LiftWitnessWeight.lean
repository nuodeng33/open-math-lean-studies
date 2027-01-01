import LiftWitnessStalk

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

variable {K C : Type*} [AddCommGroup K] (p : Input H K C)

variable {A R D : Type*} [AddCommGroup A] [AddCommGroup R] [AddCommGroup D]
   (d : Diagram A (H 0) R D) (q : PowerLaw d)

variable (cover : ∀ v, v ∈ p.allowed ↔ ∃ a, d.ch a = v)

noncomputable def bridge (cover : ∀ v, v ∈ p.allowed ↔ ∃ a, d.ch a = v) :
    (Table H ⧸ p.restrict.range) →+ (ℕ → firstOnly d q) :=
  QuotientAddGroup.lift p.restrict.range (collect d q) (by
    rintro _ ⟨z,rfl⟩
    exact (collect_zero p d q cover _).mpr ⟨z,rfl⟩)

include cover in
theorem bridge_mk (x : Table H) :
    bridge p d q cover (QuotientAddGroup.mk' p.restrict.range x) =
      collect d q x := rfl

include cover in
theorem bridge_bijective : Function.Bijective (bridge p d q cover) := by
  constructor
  · intro x y he
    have hm : bridge p d q cover (x-y) = 0 := by rw [map_sub,he,sub_self]
    obtain ⟨b,hb⟩ := QuotientAddGroup.mk'_surjective p.restrict.range (x-y)
    rw [← hb,bridge_mk,collect_zero p d q cover] at hm
    rw [← sub_eq_zero,← hb]
    exact (QuotientAddGroup.eq_zero_iff b).mpr hm
  · intro b
    obtain ⟨x,hx⟩ := collect_onto d q b
    exact ⟨QuotientAddGroup.mk' _ x,hx⟩

noncomputable def cuspEquiv (cover : ∀ v, v ∈ p.allowed ↔ ∃ a, d.ch a = v) :
    (Table H ⧸ p.restrict.range) ≃+ (ℕ → firstOnly d q) :=
  AddEquiv.ofBijective _ (bridge_bijective p d q cover)

include cover in
theorem bridge_coord (x : Table H) (i : ℕ) :
    (cuspEquiv p d q cover (QuotientAddGroup.mk' p.restrict.range x) i : D) =
      emit d (x.val (i+2) 0 (i+1)) := rfl

end LiftWitness
