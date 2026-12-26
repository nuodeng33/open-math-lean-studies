import SemilinearMass
import FirstPoleTransport

/-! Count any invariant collection of primes. This applies separately to
a union of branches, even when individual local weights can be odd. -/
namespace MultiplicationBudget.BReflection.GeometricMass
open Semilinear
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000

variable {A C : Type} [CommRing A] [CommRing C] [Algebra A C]
    [IsDedekindDomain C] [Module.Finite A C]
    (α : A ≃+* A) (g : C ≃+* C) (hc : CommutesBase α g)
    (p : Ideal A) [p.IsMaximal] (hp : BaseResidueFixed α p)

def retained (q : p.primesOver C) : Prop :=
  ∃ fix : primeAction α g hc p hp q = q, fixedResidueAuto α g hc p hp q fix = 1

theorem part_parity (hg : Function.Involutive g)
    (hn : p.map (algebraMap A C) ≠ ⊥) (S : Finset (p.primesOver C))
    (stable : ∀ q ∈ S, primeAction α g hc p hp q ∈ S)
    [DecidablePred (retained α g hc p hp)] :
    (∑ q ∈ S, q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 =
      (∑ q ∈ S.filter (retained α g hc p hp), q.val.ramificationIdx A * q.val.inertiaDeg A) % 2 := by
  classical
  let w := fun q : p.primesOver C => q.val.ramificationIdx A * q.val.inertiaDeg A
  let good := retained α g hc p hp
  have invol := primeAction_involutive α g hc p hp hg
  have even : Even (∑ q ∈ S.filter (fun q => ¬ good q), w q) := by
    apply even_weight_sum _ (primeAction α g hc p hp) w invol
    · intro q hq
      obtain ⟨hs,hq⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨stable q hs, fun h => ?_⟩
      have he : primeAction α g hc p hp q = q := by
        obtain ⟨hf,_⟩ := h
        exact hf.symm.trans (invol q)
      exact hq (he ▸ h)
    · intro q
      unfold w
      rw [ramification_preserved α g hc p hp hn,inertia_preserved α g hc p hp]
    · intro q hq fix
      exact fixed_nontrivial_even α g hc p hp hg q fix fun h =>
        (Finset.mem_filter.mp hq).2 ⟨fix,h⟩
  change (∑ q ∈ S,w q)%2 = (∑ q ∈ S.filter good,w q)%2
  calc
    _ = ((∑ q ∈ S.filter good,w q) + ∑ q ∈ S.filter (fun q => ¬good q),w q)%2 :=
      congrArg (fun n => n%2) (Finset.sum_filter_add_sum_filter_not S good w).symm
    _ = _ := by rw [Nat.add_mod,Nat.even_iff.mp even,add_zero,Nat.mod_mod]

section
variable {L : Type} [Field L] [Algebra A L]
local notation "B" => integralClosure A L

/-- The reflection can move a prime while preserving the sizes of all
coordinates. A sign correction belongs to the original field. -/
theorem regular_reflection (σ : L ≃+* L) (comm : CommutesBase α σ)
    (hs : Function.Involutive σ) (q : p.primesOver B)
    (x : L) (sign : σ x = x ∨ σ x = -x) (reg : regular q.val x) :
    regular (primeAction α (restrictInvolution α σ comm hs)
      (restrict_commutes α σ comm hs) p hp q).val x := by
  let u := restrictInvolution α σ comm hs
  let r := primeAction α u (restrict_commutes α σ comm hs) p hp q
  have hpre : r.val.comap u.toRingHom = q.val :=
    Ideal.comap_map_of_bijective _ u.bijective
  have h := regular_map q.val r.val u.toRingHom σ.toRingHom (fun _ => rfl) hpre x reg
  change regular r.val (σ x) at h
  rcases sign with he|he
  · rw [he] at h
    exact h
  · rw [he] at h
    obtain ⟨a,ha⟩ := h
    exact ⟨-a,by rw [map_neg,ha,neg_neg]⟩

end
#print axioms part_parity
#print axioms regular_reflection
end
end MultiplicationBudget.BReflection.GeometricMass
