import FirstPeakPartition
import FirstPeakDilate

/-! A single scaled target and one row input retain both original
monic divisions. The coefficient estimates below concern the target and
the five leading input coordinates only. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open MF25.ReflectionSixthPacket.Dilation
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ)

structure Model (Y : K[X]) (w : RowInput K) : Prop where
  center : Centered Y 32
  small : ∀ j : Fin 31, v (Y.coeff j.val)<1
  a : v w.a≤1
  b : v w.b≤1
  d : v w.d≤1
  f : v w.f≤1
  g : v w.g≤1
  solve : rows Y w=0

variable [Algebra PencilField K]

def targetAt (x : AffineB.Fiber (target K dst₁)) (ρ : K) :=
  MF25.ReflectionSixthPacket.Dilation.scale ρ 32 (AffineB.F x.val)
def inputAt (x : AffineB.Fiber (target K dst₁)) (ρ : K) := dilate ρ (origInput x.val)

variable {v} (hc : CenteredAtZero v) {x : AffineB.Fiber (target K dst₁)} {ρ : K}
    (h : Passage v x ρ)
include h

theorem Passage.coefficient (j : Fin 31) :
    (targetAt x ρ).coeff j.val=ρ^(32-j.val)*target K dst₁ j := by
  rw [targetAt,exact_slot h.nz 32 j.val (by omega)]
  exact congrArg (ρ^(32-j.val)* ·) (congrFun ((AffineB.output_iff x.val _).mp x.property) j)

include hc in
theorem Passage.model : Model v (targetAt x ρ) (inputAt x ρ) := by
  have hy := AffineB.F_top x.val
  refine ⟨centered h.nz hy (by decide),?_,h.top.1,h.top.2.1,h.top.2.2.1,h.F,h.G,
    rows_dilate h.nz hy _ (original_rows x.val)⟩
  intro j
  rw [h.coefficient,target_eq]
  exact Six.small_times v (by rw [map_pow]; exact pow_lt_one₀ zero_le h.small (by omega))
    (hc.bound _)

theorem Passage.factor :
    secD (targetAt x ρ) (inputAt x ρ)=
      MF25.ReflectionSixthPacket.Dilation.scale ρ 12 (AffineB.twelfth x.val) := by
  rw [targetAt,inputAt,D_dilates h.nz (AffineB.F_top x.val),(original_factors x.val).2]

theorem Passage.high :
    Six.top (secD (targetAt x ρ) (inputAt x ρ)) 12=(highCoeffs x.val).atScale ρ := by
  rw [h.factor]
  unfold highCoeffs Six.top Six.atScale
  simp only [exact_slot h.nz 12 _ (by decide : 12-2≤12),
    exact_slot h.nz 12 _ (by decide : 12-3≤12),
    exact_slot h.nz 12 _ (by decide : 12-4≤12),
    exact_slot h.nz 12 _ (by decide : 12-5≤12),
    exact_slot h.nz 12 _ (by decide : 12-6≤12),
    exact_slot h.nz 12 _ (by decide : 12-7≤12)]

#print axioms Passage.coefficient
#print axioms Passage.model
#print axioms Passage.factor
#print axioms Passage.high
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
