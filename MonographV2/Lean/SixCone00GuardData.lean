import SixCone00InputData
import DyadicJetBounds
namespace ChapterSixVolume
def sixConeExternalIndex (j:Fin 26):Fin 38 :=
  ⟨if j.val<24 then 13+j.val else if j.val=24 then 11 else 37,by
    split
    · omega
    · split <;> omega⟩

/-- This checks all original external affine rows, not just a permutation
of numerical endpoints. The first 24 are the original weighted slots,
then tau and kappa. -/
theorem sixCone00_external_shape :
    (∀ j:Fin 26,sixCone00Centers.getD (sixConeExternalIndex j).val (0,1)=(0,1)) ∧
    (∀ j:Fin 26, (sixCone00Rows.getD (sixConeExternalIndex j).val #[]).getD j.val (0,1)=sixCone00Eps.getD j.val (0,1)) ∧
    (∀ j:Fin 26,∀ k:Fin 38,k.val≠j.val→(sixCone00Rows.getD (sixConeExternalIndex j).val #[]).getD k.val (0,1)=(0,1)) := by
  decide +kernel

def sixConeWeights : Array Nat := #[2,3,2,4,3,5,4,6,5,7,6,8,7,9,8,10,9,11,10,12,11,13,12,13,3,4]

theorem sixCone00_eps_exact : ∀ j:Fin 26,
    let e:=sixCone00Eps.getD j.val (0,1)
    let k:=sixConeWeights.getD j.val 0
    0<e.2 ∧ e.1*(10000:ℤ)^k=e.2*(315:ℤ)^k := by decide +kernel

def sixCone00XiJet : DyadicJet (Fin 38) (Fin sixTauK) :=
  (sixCone00Input (12:Fin 38)).thaw 38 sixTauK

/-- Original cone guard 1/500 < xi < eta/9, eta=315/10000. -/
theorem sixCone00_xi_guard_check :
    sixCone00S < 500*(sixCone00XiJet.c.lo-sixCone00XiJet.normA) ∧
    90000*(sixCone00XiJet.c.hi+sixCone00XiJet.normA)<315*sixCone00S := by decide +kernel
end ChapterSixVolume
