import KSFullUnarySwap

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ Sec Data V R X I)
variable {A : Type} [AddCommGroup A] [Module ℂ A]

def first (b : Bool) : I := if b then 0 else 2
def second (b : Bool) : I := if b then 1 else 3

def equations (b : Bool) := (X (first b),X (second b))

theorem equation (b : Bool) : equations b = if b then KSDeck.g else KSDeck.f := by
  cases b <;> rfl

theorem differs (b : Bool) : second b ≠ first b := by cases b <;> decide

theorem locus (b : Bool) (z : V) :
    KSReframe.normal b z ↔ z (first b)=0 ∧ z (second b)=0 := by cases b <;> rfl

theorem scalarIdeal (b : Bool) (p : R) : ideal (equations b) p ↔
    ∀ z, KSReframe.normal b z → p.val z=0 := by
  rw [equations,KSDeck.ker _ _ (differs b)]
  constructor
  · intro h z u
    obtain ⟨a,c⟩ := (locus _ _).mp u
    have e := congrArg (fun v : R => v.val z) h
    change p.val (KSGerm.clip (first b) (KSGerm.clip (second b) z)) = 0 at e
    rwa [KSGerm.clipFree c,KSGerm.clipFree a] at e
  intro h
  apply Subtype.ext
  funext z
  exact h _ ((locus _ _).mpr (KSPatch.zeroCoords _ _ (Ne.symm (differs b)) _))

theorem regularBack {B C : Type} [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] (q : B ≃ₗ[R] C) {x : R × R} (h : Regular x C) :
    Regular x B := by
  constructor
  · intro y e
    apply q.injective
    rw [map_zero]
    exact h.first _ (by rw [←map_smul,e,map_zero])
  intro a c t
  obtain ⟨z,r⟩ := h.next (q a) (q c) (by rw [←map_smul,←map_smul,t])
  exact ⟨q.symm z,by rw [←map_smul,←r,q.symm_apply_apply]⟩

theorem regularPi {B : Type} [AddCommGroup B] [Module R B] {x : R × R}
    (h : Regular x B) (J : Type) : Regular x (J → B) := by
  constructor
  · intro y e
    exact funext fun i => h.first _ (congrFun e i)
  intro a c t
  choose z r using fun i => h.next (a i) (c i) (congrFun t i)
  exact ⟨z,funext r⟩

variable [FiniteDimensional ℂ A]

theorem legitimate (b : Bool) : Regular (equations b) (Coef A) :=
  regularPi (regularBack (KSDeck.coordinates (Module.finBasis ℂ A))
    (regularPi (KSDeck.regularPair _ _ (differs b)) _)) _

theorem sectionIdeal (b : Bool) (x : Sec A) :
    ideal (equations b) x ↔ ∀ z, KSReframe.normal b z → x.val z = 0 := by
  let e := Module.finBasis ℂ A
  let q := KSDeck.coordinates e
  constructor
  · intro h z k
    have p : ideal (equations b) (q x) := ideal_linear q.toLinearMap h
    apply e.forall_coord_eq_zero_iff.mp
    exact fun i => (scalarIdeal _ _).mp ((coordinateIdeal _).mp p i) z k
  intro h
  have p : ideal (equations b) (q x) := by
    apply (coordinateIdeal _).mpr
    intro i
    apply (scalarIdeal _ _).mpr
    intro z k
    change e.coord i (x.val z) = 0
    rw [h _ k,map_zero]
  simpa using ideal_linear q.symm.toLinearMap p

theorem fullIdeal (b : Bool) (x : Coef A) :
    ideal (equations b) x ↔ ∀ m z, KSReframe.normal b z → (x m).val z=0 := by
  rw [coordinateIdeal]
  exact forall_congr' fun _ => sectionIdeal _ _

end
end KSUnary