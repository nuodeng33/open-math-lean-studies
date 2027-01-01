import LiftWitnessSequence

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

variable (L : AddSubgroup (H 0))

def observe : Table H →+ (ℕ → H 0 ⧸ L) where
  toFun x i := QuotientAddGroup.mk' L (limits.symm x i)
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp

theorem all_quotients : Function.Surjective (observe L) := by
  intro c
  choose a ha using fun i => QuotientAddGroup.mk'_surjective L (c i)
  refine ⟨limits a,?_⟩
  funext i
  change QuotientAddGroup.mk' L (limits.symm (limits a) i) = c i
  rw [AddEquiv.symm_apply_apply,ha]

theorem detect (x : Table H) :
    observe L x = 0 ↔ ∀ i, x.val (i+2) 0 (i+1) ∈ L := by
  constructor
  · intro he i
    exact (QuotientAddGroup.eq_zero_iff (x.val (i+2) 0 (i+1))).mp (congrFun he i)
  · intro he
    funext i
    exact (QuotientAddGroup.eq_zero_iff (x.val (i+2) 0 (i+1))).mpr (he i)

theorem same_read (x y : Table H) :
    observe L x = observe L y ↔
      ∀ i, x.val (i+2) 0 (i+1) - y.val (i+2) 0 (i+1) ∈ L := by
  rw [← sub_eq_zero,← map_sub,detect]
  rfl

end LiftWitness
