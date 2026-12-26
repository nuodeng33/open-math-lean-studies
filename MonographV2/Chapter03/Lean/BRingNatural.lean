import BRawMapAction
namespace MultiplicationBudget.BOrderedRing
noncomputable section
variable {R S : Type} [CommRing R] [CommRing S] (f:R→+*S)
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

theorem forwardLabels_map (x:Labels R) :
    f ∘ forwardLabels x=forwardLabels (f ∘ x) := by
  funext i
  fin_cases i <;> simp [Function.comp_apply,forwardLabels,encode,forward,AffineB.params,toGates,
      prefixData,head,addHigh,spread,tail,adjustLow,convert
      ,smul_eq_mul,map_ofNat]

lemma sourceGuard_map (x:Labels R) : f (AffineB.sourceGuard x)=AffineB.sourceGuard (f ∘ x) := by
  simp [AffineB.sourceGuard,map_ofNat,Function.comp_apply]

variable [Algebra ℚ R] [Algebra ℚ S]
variable (φ:R→ₐ[ℚ] S)
theorem inverseLabels_map (z:Labels R) (j:R) (hj:AffineB.h z*j=1) :
    φ ∘ inverseLabels z j=inverseLabels (φ ∘ z) (φ j) := by
  have hm : AffineB.h (φ ∘ z)*φ j=1 := by
    change AffineB.h (φ.toRingHom ∘ z)*φ.toRingHom j=1
    rw [←AffineB.map_h,←map_mul,hj,map_one]
  have hZ : forwardLabels (φ ∘ inverseLabels z j)=φ ∘ z := by
    change forwardLabels (φ.toRingHom ∘ inverseLabels z j)=φ.toRingHom ∘ z
    rw [←forwardLabels_map,forwardLabels_inverse _ _ hj]
  have hS : AffineB.sourceGuard (φ ∘ inverseLabels z j)*φ j=1 := by
    rw [←forwardLabels_guard,hZ];exact hm
  rw [←inverseLabels_forward _ _ hS,hZ]

#print axioms forwardLabels_map
#print axioms inverseLabels_map
end
end MultiplicationBudget.BOrderedRing
