module

public import MAISDecayPlane

@[expose] public section
/-! The same pullback handles every adjacent mask. In particular its
directional derivative does not pretend all weak masks are realizable. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set
open scoped Classical
variable {J : Type} [Fintype J] {C : J → Cell}

def blocks (C : J → Cell) : (J → S5 → ℝ) →L[ℝ] Scores S5 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z a b c => ∑ j, if (C j).A a ∧ (C j).B b then z j c else 0
    map_add' := by
      intro x y
      funext a b c
      simp only [Pi.add_apply,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    map_smul' := by
      intro t z
      funext a b c
      simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp }

def effective (p : Plane J) : J → S5 → ℝ := fun j c => p.1 j * p.2.2 j c
def deltaEff (p v : Plane J) : J → S5 → ℝ :=
  fun j c => v.1 j * p.2.2 j c + p.1 j * v.2.2 j c

def scores (C : J → Cell) (p : Plane J) := blocks C (effective p)
def penalty (p v : Plane J) :=
  ∑ j, (60 * (p.1 j*v.1 j+p.2.1 j*v.2.1 j) + ∑ c, p.2.2 j c*v.2.2 j c)
def restricted (C : J → Cell) (r : ℝ) (p : Plane J) :=
  dataCost (scores C p) + r * penalty p p
def bits (m : BitGate J S5) : Gate J S5 := fun j a b => if m j a b then 1 else 0

theorem scores_cont (C : J → Cell) : Continuous (scores C) :=
  (blocks C).continuous.comp (by unfold effective; fun_prop)

omit [Fintype J] in
theorem mask_input (hc : ∀ j, (C j).Regular) {m : BitGate J S5}
    (hm : network C ∈ wallSet m) (p : Plane J) (j : J) (a b : S5) :
    bits m j a b * ((liftPlane C p).1 j a + (liftPlane C p).2.1 j b) =
      if (C j).A a ∧ (C j).B b then p.1 j else 0 := by
  have h := hm j a b
  have hh := (C j).hpos (hc j).good
  by_cases ha : (C j).A a <;> by_cases hb : (C j).B b <;> by_cases hx : m j a b <;>
    simp [bits,liftPlane,Cell.xu,Cell.xv,network,Cell.u,Cell.v,ha,hb,hx] at h ⊢ <;>
    linarith

theorem mask_value (hc : ∀ j, (C j).Regular) {m : BitGate J S5}
    (hm : network C ∈ wallSet m) (p : Plane J) :
    maskedLogit (bits m) (liftPlane C p) = scores C p := by
  funext a b c
  change (∑ j, bits m j a b * ((liftPlane C p).1 j a + (liftPlane C p).2.1 j b)
    * p.2.2 j c) = ∑ j, if (C j).A a ∧ (C j).B b then p.1 j * p.2.2 j c else 0
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mask_input hc hm]
  split_ifs <;> simp

theorem mask_velocity (hc : ∀ j, (C j).Regular) {m : BitGate J S5}
    (hm : network C ∈ wallSet m) (p v : Plane J) :
    logitsDelta (bits m) (liftPlane C p) (liftPlane C v) = blocks C (deltaEff p v) := by
  funext a b c
  unfold logitsDelta
  change _ = ∑ j, if (C j).A a ∧ (C j).B b then v.1 j*p.2.2 j c+p.1 j*v.2.2 j c else 0
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_add,← mul_assoc,← mul_assoc,mask_input hc hm,mask_input hc hm]
  split_ifs <;> simp [liftPlane]

theorem plane_derivative (hc : ∀ j, (C j).Regular) {m : BitGate J S5}
    (hm : network C ∈ wallSet m) (p v : Plane J) (r : ℝ) :
    fderiv ℝ (chartEnergy r m) (liftPlane C p) (liftPlane C v) =
      dataGrad (scores C p) (blocks C (deltaEff p v)) + 2*r*penalty p v := by
  change fderiv ℝ (maskedEnergy (bits m) r) _ _ = _
  rw [masked_deriv, mask_value hc hm, mask_velocity hc hm, pairing_plane hc]
  rfl

theorem near_plane (hc : ∀ j, (C j).Regular) :
    ∀ᶠ z in 𝓝 (network C), ∀ p, liftPlane C p = z →
        networkLogits z.1 z.2.1 z.2.2 = scores C p ∧
        ∀ r, energy r z = restricted C r p := by
  have H := closed_charts (G:=S5) (ι:=J) 0
  filter_upwards [H.shrink (network C)] with z hz p hp
  obtain ⟨m,hm⟩ := H.cover z
  have he : networkLogits z.1 z.2.1 z.2.2 = scores C p := by
    rw [← mask_value hc (hz _ hm),hp]
    funext a b c
    unfold networkLogits maskedLogit
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := hm i a b
    by_cases h' : m i a b
    · simp only [if_pos h'] at h
      simp [bits,h',max_eq_right h,mul_comm]
    · simp only [if_neg h'] at h
      simp [bits,h',max_eq_left h]
  refine ⟨he,fun r => ?_⟩
  change dataCost (networkLogits z.1 z.2.1 z.2.2) + r * sizeSq z = _
  rw [he,← hp,← parameterPair_self,pairing_plane hc]
  rfl

theorem initial_scores (hc : ∀ j, (C j).Regular) :
    networkLogits (network C).1 (network C).2.1 (network C).2.2 = scores C (initial C) ∧
    ∀ r, energy r (network C) = restricted C r (initial C) :=
  (near_plane hc).self_of_nhds _ (lifted_initial _)

#print axioms initial_scores
#print axioms plane_derivative
end
end MAIS.CosetSelection
