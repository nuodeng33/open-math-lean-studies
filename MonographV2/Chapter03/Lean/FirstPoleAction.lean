import FirstPoleSubset
import FirstPoleFilter

/-! Descent of strict inequalities and complements through an involution
of the normalization. No choice of uniformizer is involved. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear Ideal
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {A E : Type} [CommRing A] [Field E] [Algebra A E]
  (α : A ≃+* A) (σ : E ≃+* E) (comm : CommutesBase α σ)
  (hs : Function.Involutive σ) (p : Ideal A) [p.IsMaximal]
  (hp : BaseResidueFixed α p)
local notation "B" => integralClosure A E

def onPlace := primeAction α (restrictInvolution α σ comm hs)
  (restrict_commutes α σ comm hs) p hp

theorem moved_twice : Function.Involutive (onPlace α σ comm hs p hp) :=
  primeAction_involutive _ _ _ _ _ (restrict_involutive α σ comm hs)

theorem move_regular (q : p.primesOver B) (x : E) (h : regular q.val x) :
    regular (onPlace α σ comm hs p hp q).val (σ x) := by
  let g := restrictInvolution α σ comm hs
  have eq : (onPlace α σ comm hs p hp q).val.comap g.toRingHom = q.val :=
    Ideal.comap_map_of_bijective _ g.bijective
  exact regular_map q.val (onPlace α σ comm hs p hp q).val g.toRingHom σ.toRingHom
    (fun _ => rfl) eq x h

theorem moved_regular (q : p.primesOver B) (x : E) :
    regular (onPlace α σ comm hs p hp q).val x ↔ regular q.val (σ x) := by
  constructor
  · intro h
    have hr := move_regular α σ comm hs p hp _ x h
    rw [moved_twice α σ comm hs p hp q] at hr
    exact hr
  intro h
  have hr := move_regular α σ comm hs p hp q (σ x) h
  rw [hs x] at hr
  exact hr

theorem moved_small (q : p.primesOver B) (x : E) :
    inMaximal E p (onPlace α σ comm hs p hp q) x ↔ inMaximal E p q (σ x) := by
  rw [inMaximal,inMaximal,moved_regular,map_inv₀,map_eq_zero_iff _ σ.injective]

theorem move_poles {ι : Type} (x : ι → E)
    (sign : ∀ i, σ (x i) = x i ∨ σ (x i) = -x i)
    (q : p.primesOver B) (hq : ¬∀ j, regular q.val (x j)) :
    ¬∀ j, regular (onPlace α σ comm hs p hp q).val (x j) := by
  intro h
  apply hq
  intro j
  have m : regular (onPlace α σ comm hs p hp (onPlace α σ comm hs p hp q)).val (x j) :=
    regular_reflection α p hp σ comm hs _ (x j) (sign j) (h j)
  rw [moved_twice α σ comm hs p hp q] at m
  exact m

#print axioms moved_twice
#print axioms moved_regular
#print axioms moved_small
#print axioms move_poles
end
end MultiplicationBudget.BReflection.GeometricMass
