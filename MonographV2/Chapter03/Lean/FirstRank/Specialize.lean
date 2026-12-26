import FirstRank.Parameters
import FirstRank.LiftPoint

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 130000

variable {E : Type} [Field E] [CharZero E]
variable (V : ValuationSubring E)
local notation "ρ" => IsLocalRing.residue V
local notation "κ" => IsLocalRing.ResidueField V

omit [CharZero E] in
theorem integral_kernel (z : Point E) (hz : IntegralPoint V z) (H : Kernel z) :
    Kernel (integralPoint V z hz) := by
  have he : Kernel (liftPoint (SubringClass.subtype V) (integralPoint V z hz)) := H
  constructor
  · apply SubringClass.subtype_injective V
    simpa only [row13,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r13
  · apply SubringClass.subtype_injective V
    simpa only [row12,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r12
  · apply SubringClass.subtype_injective V
    simpa only [row11,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r11
  · apply SubringClass.subtype_injective V
    simpa only [row10,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r10
  · apply SubringClass.subtype_injective V
    simpa only [row9,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r9
  · apply SubringClass.subtype_injective V
    simpa only [row8,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r8
  · apply SubringClass.subtype_injective V
    simpa only [row7,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r7
  · apply SubringClass.subtype_injective V
    simpa only [row6,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r6
  · apply SubringClass.subtype_injective V
    simpa only [row5,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r5
  · apply SubringClass.subtype_injective V
    simpa only [row4,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r4
  · apply SubringClass.subtype_injective V
    simpa only [row3,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r3
  · apply SubringClass.subtype_injective V
    simpa only [row2,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r2
  · apply SubringClass.subtype_injective V
    simpa only [row1,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r1
  · apply SubringClass.subtype_injective V
    simpa only [row0,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using he.r0

variable {R S : Type} [CommRing R] [CommRing S]

lemma slot_map0 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 0) = parameters (liftPoint φ z) (φ u) 0 := by
  change φ (z.B-(2*u^2)) = φ z.B-(2*(φ u)^2)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map1 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 1) = parameters (liftPoint φ z) (φ u) 1 := by
  change φ (z.C1-(3*u^3)) = φ z.C1-(3*(φ u)^3)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map2 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 2) = parameters (liftPoint φ z) (φ u) 2 := by
  change φ (z.C0-(5*u^4)) = φ z.C0-(5*(φ u)^4)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map3 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 3) = parameters (liftPoint φ z) (φ u) 3 := by
  change φ (z.M-(z.K^2 + 7*u^2)) = φ z.M-((φ z.K)^2 + 7*(φ u)^2)
  simp only [map_sub,map_pow,map_ofNat,map_mul,map_add]

lemma slot_map4 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 4) = parameters (liftPoint φ z) (φ u) 4 := by
  change φ (z.N-(z.A^3 + z.K^3 + 11*u^3)) = φ z.N-((φ z.A)^3 + (φ z.K)^3 + 11*(φ u)^3)
  simp only [map_sub,map_pow,map_ofNat,map_mul,map_add]

lemma slot_map5 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 5) = parameters (liftPoint φ z) (φ u) 5 := by
  change φ (z.I-(13*u^4)) = φ z.I-(13*(φ u)^4)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map6 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 6) = parameters (liftPoint φ z) (φ u) 6 := by
  change φ (z.J-(17*u^5)) = φ z.J-(17*(φ u)^5)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map7 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 7) = parameters (liftPoint φ z) (φ u) 7 := by
  change φ (z.L-(z.K^6 + 19*u^6)) = φ z.L-((φ z.K)^6 + 19*(φ u)^6)
  simp only [map_sub,map_pow,map_ofNat,map_mul,map_add]

lemma slot_map8 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 8) = parameters (liftPoint φ z) (φ u) 8 := by
  change φ (z.a-(z.K^2 + 23*u^2)) = φ z.a-((φ z.K)^2 + 23*(φ u)^2)
  simp only [map_sub,map_pow,map_ofNat,map_mul,map_add]

lemma slot_map9 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 9) = parameters (liftPoint φ z) (φ u) 9 := by
  change φ (z.p-(z.A^4 + 29*u^4)) = φ z.p-((φ z.A)^4 + 29*(φ u)^4)
  simp only [map_sub,map_pow,map_ofNat,map_mul,map_add]

lemma slot_map10 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 10) = parameters (liftPoint φ z) (φ u) 10 := by
  change φ (z.y-(31*u^2)) = φ z.y-(31*(φ u)^2)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map11 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 11) = parameters (liftPoint φ z) (φ u) 11 := by
  change φ (z.f-(37*u^4)) = φ z.f-(37*(φ u)^4)
  simp only [map_sub,map_pow,map_ofNat,map_mul]

lemma slot_map12 (φ : R →+* S) (z : Point R) (u : R) :
    φ (parameters z u 12) = parameters (liftPoint φ z) (φ u) 12 := by
  change φ (z.o-(z.A^8 + 41*u^8)) = φ z.o-((φ z.A)^8 + 41*(φ u)^8)
  simp only [map_sub,map_pow,map_ofNat,map_mul,map_add]

omit [CharZero E] in
theorem boundary_sliced (z : Point E) (u : E) (t : V)
    (ht : ρ t = 0) (h : ∀ i, parameters z u i ∈ V)
    (hz : IntegralPoint V (weighted z (t:E))) (w : V) (hw : (w:E) = u*(t:E)) :
    Sliced (liftPoint ρ (integralPoint V _ hz)) (ρ w) := by
  let v := integralPoint V _ hz
  let ι := SubringClass.subtype V
  have hi : liftPoint ι v = weighted z (t:E) := rfl
  have hw' : ι w = u*(t:E) := hw
  constructor
  · let a : V := ⟨parameters z u 0,h 0⟩
    have he : parameters v w 0 = a*t^2 := by
      apply SubringClass.subtype_injective V
      rw [slot_map0,hi,hw',map_mul,map_pow]
      exact scaled_slot0 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 0 = 0
    rw [←slot_map0,he,map_mul,map_pow,ht,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 1,h 1⟩
    have he : parameters v w 1 = a*t^3 := by
      apply SubringClass.subtype_injective V
      rw [slot_map1,hi,hw',map_mul,map_pow]
      exact scaled_slot1 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 1 = 0
    rw [←slot_map1,he,map_mul,map_pow,ht,zero_pow (by decide : 3 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 2,h 2⟩
    have he : parameters v w 2 = a*t^4 := by
      apply SubringClass.subtype_injective V
      rw [slot_map2,hi,hw',map_mul,map_pow]
      exact scaled_slot2 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 2 = 0
    rw [←slot_map2,he,map_mul,map_pow,ht,zero_pow (by decide : 4 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 3,h 3⟩
    have he : parameters v w 3 = a*t^2 := by
      apply SubringClass.subtype_injective V
      rw [slot_map3,hi,hw',map_mul,map_pow]
      exact scaled_slot3 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 3 = 0
    rw [←slot_map3,he,map_mul,map_pow,ht,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 4,h 4⟩
    have he : parameters v w 4 = a*t^3 := by
      apply SubringClass.subtype_injective V
      rw [slot_map4,hi,hw',map_mul,map_pow]
      exact scaled_slot4 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 4 = 0
    rw [←slot_map4,he,map_mul,map_pow,ht,zero_pow (by decide : 3 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 5,h 5⟩
    have he : parameters v w 5 = a*t^4 := by
      apply SubringClass.subtype_injective V
      rw [slot_map5,hi,hw',map_mul,map_pow]
      exact scaled_slot5 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 5 = 0
    rw [←slot_map5,he,map_mul,map_pow,ht,zero_pow (by decide : 4 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 6,h 6⟩
    have he : parameters v w 6 = a*t^5 := by
      apply SubringClass.subtype_injective V
      rw [slot_map6,hi,hw',map_mul,map_pow]
      exact scaled_slot6 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 6 = 0
    rw [←slot_map6,he,map_mul,map_pow,ht,zero_pow (by decide : 5 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 7,h 7⟩
    have he : parameters v w 7 = a*t^6 := by
      apply SubringClass.subtype_injective V
      rw [slot_map7,hi,hw',map_mul,map_pow]
      exact scaled_slot7 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 7 = 0
    rw [←slot_map7,he,map_mul,map_pow,ht,zero_pow (by decide : 6 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 8,h 8⟩
    have he : parameters v w 8 = a*t^2 := by
      apply SubringClass.subtype_injective V
      rw [slot_map8,hi,hw',map_mul,map_pow]
      exact scaled_slot8 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 8 = 0
    rw [←slot_map8,he,map_mul,map_pow,ht,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 9,h 9⟩
    have he : parameters v w 9 = a*t^4 := by
      apply SubringClass.subtype_injective V
      rw [slot_map9,hi,hw',map_mul,map_pow]
      exact scaled_slot9 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 9 = 0
    rw [←slot_map9,he,map_mul,map_pow,ht,zero_pow (by decide : 4 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 10,h 10⟩
    have he : parameters v w 10 = a*t^2 := by
      apply SubringClass.subtype_injective V
      rw [slot_map10,hi,hw',map_mul,map_pow]
      exact scaled_slot10 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 10 = 0
    rw [←slot_map10,he,map_mul,map_pow,ht,zero_pow (by decide : 2 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 11,h 11⟩
    have he : parameters v w 11 = a*t^4 := by
      apply SubringClass.subtype_injective V
      rw [slot_map11,hi,hw',map_mul,map_pow]
      exact scaled_slot11 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 11 = 0
    rw [←slot_map11,he,map_mul,map_pow,ht,zero_pow (by decide : 4 ≠ 0),mul_zero]
  · let a : V := ⟨parameters z u 12,h 12⟩
    have he : parameters v w 12 = a*t^8 := by
      apply SubringClass.subtype_injective V
      rw [slot_map12,hi,hw',map_mul,map_pow]
      exact scaled_slot12 z u (t:E)
    apply sub_eq_zero.mp
    change parameters (liftPoint ρ v) (ρ w) 12 = 0
    rw [←slot_map12,he,map_mul,map_pow,ht,zero_pow (by decide : 8 ≠ 0),mul_zero]

#print axioms integral_kernel
#print axioms boundary_sliced

end
end MultiplicationBudget.BReflection.FirstRank
