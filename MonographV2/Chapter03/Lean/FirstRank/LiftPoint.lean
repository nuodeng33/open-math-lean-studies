import FirstRank.Point

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000


variable {R S : Type} [CommRing R] [CommRing S]

theorem Kernel.map {z : Point R} (h : Kernel z) (φ : R →+* S) :
    Kernel (liftPoint φ z) := by
  constructor
  · simpa only [row13,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r13
  · simpa only [row12,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r12
  · simpa only [row11,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r11
  · simpa only [row10,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r10
  · simpa only [row9,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r9
  · simpa only [row8,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r8
  · simpa only [row7,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r7
  · simpa only [row6,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r6
  · simpa only [row5,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r5
  · simpa only [row4,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r4
  · simpa only [row3,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r3
  · simpa only [row2,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r2
  · simpa only [row1,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r1
  · simpa only [row0,liftPoint,map_mul,map_pow,map_add,map_sub,map_neg,map_ofNat,map_zero] using congrArg φ h.r0


#print axioms Kernel.map

end
end MultiplicationBudget.BReflection.FirstRank
