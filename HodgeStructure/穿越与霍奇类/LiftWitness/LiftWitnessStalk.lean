import LiftWitnessComparison

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

variable {K C : Type*} [AddCommGroup K] (p : Input H K C)

variable {A R D : Type*} [AddCommGroup A] [AddCommGroup R] [AddCommGroup D]
   (d : Diagram A (H 0) R D) (q : PowerLaw d)

variable (cover : ∀ v, v ∈ p.allowed ↔ ∃ a, d.ch a = v)

def firstOnly (q : PowerLaw d) : AddSubgroup D :=
  (q.f - (2:ℕ) • AddMonoidHom.id D).ker

theorem first_iff (z : D) :
    z ∈ firstOnly d q ↔ ∃ v, emit d v = z := by
  change q.f z - (2:ℕ) • z = 0 ↔ _
  rw [sub_eq_zero,no_other_low]

def collect : Table H →+ (ℕ → firstOnly d q) where
  toFun x i := ⟨emit d (limits.symm x i),(first_iff d q _).mpr ⟨_,rfl⟩⟩
  map_zero' := by
    funext i
    apply Subtype.ext
    change emit d (limits.symm 0 i) = 0
    simp
  map_add' x y := by
    funext i
    apply Subtype.ext
    change emit d (limits.symm (x+y) i) = emit d (limits.symm x i) + emit d (limits.symm y i)
    simp

theorem collect_onto : Function.Surjective (collect d q) := by
  intro b
  choose a ha using fun i => (first_iff d q (b i).1).mp (b i).2
  refine ⟨limits a,?_⟩
  funext i
  apply Subtype.ext
  change emit d (limits.symm (limits a) i) = _
  rw [AddEquiv.symm_apply_apply]
  exact ha i

include cover in
theorem collect_zero (x : Table H) :
    collect d q x = 0 ↔ ∃ z, p.restrict z = x := by
  rw [simultaneous p d cover]
  constructor
  · intro h i
    exact congrArg (fun e : firstOnly d q => (e : D)) (congrFun h i)
  · intro h
    funext i
    exact Subtype.ext (h i)

end LiftWitness
