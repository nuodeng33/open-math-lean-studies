import CarryLoss

namespace Sections
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def pairImage (a : Submodule K V) (b : Submodule K (Dual K V)) :=
  a.map b.dualCoannihilator.mkQ

theorem mutual_rank (a : Submodule K V) (b : Submodule K (Dual K V)) :
    finrank K (pairImage a b) + finrank K (a ⊓ b.dualCoannihilator : Submodule K V) =
    finrank K a := by
  have h := map_rank b.dualCoannihilator.mkQ a
  rwa [Submodule.ker_mkQ] at h

theorem both_losses (a : Submodule K V) (b : Submodule K (Dual K V)) {r s : ℕ}
    (ha : finrank K V ≤ finrank K a + r) (hb : finrank K V ≤ finrank K b + s) :
    finrank K V ≤ finrank K (pairImage a b) + r+s := by
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq b
  have hw := mutual_rank a b
  have ht := Submodule.finrank_mono (show a ⊓ b.dualCoannihilator ≤ b.dualCoannihilator from
    inf_le_right)
  omega

end
end Sections
