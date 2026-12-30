import KSFullConeRowsSum

namespace KSOffKoszul
open Filter Topology KSKoszul KSHomotopy KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSConeRows (Family)
open KSDeflate (onePlain doublePlain)
open KSSlot (single paired position)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {ρ : V → V} {a b c d : V → ℂ}

theorem lowers (r s : ℂ) (n : ℤ) (x : Box M) (hx : x ∈ single M n) :
    lower r s x ∈ single M (n+(-1)) := by
  intro j h
  apply grade r s (n+1).toNat x
  · intro i t
    exact hx i (by rw [KSSlot.index];omega)
  rw [KSSlot.index] at h
  omega

theorem lowersPair (r s u v : ℂ) (n : ℤ) (x : Both M) (hx : x ∈ paired M n) :
    two r s u v x ∈ paired M (n+(-1)) := by
  rw [KSSlot.access] at hx ⊢
  intro i j h
  apply gradeTwo r s u v (n+2).toNat x
  · funext k l
    rw [part]
    split
    · rfl
    exact (hx k l (by rw [KSSlot.index,KSSlot.index];omega)).symm
  rw [KSSlot.index,KSSlot.index] at h
  omega

theorem separate (r s : ℂ) (x : Box M) :
    lower r s x = r • lower (1:ℂ) 0 x + s • lower (0:ℂ) 1 x := by
  funext i
  fin_cases i <;> simp [lower,sub_eq_neg_add]

end
end KSOffKoszul