import SixCone00GuardData
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section

/-- Original Ω-dominant row test: the actual unknown scale is xi/Omega,
not a separately chosen scale. The upper guard is the original eta/9. -/
theorem sixCone_required_row (ell Ω ξ:ℝ) (k:ℕ)
    (hΩ:Ω≠0) (hξ:0<ξ) (hguard:ξ<(315/10000:ℝ)/9)
    (hrow:|ell|≤(9*|Ω|)^k):
    |ell*(ξ/Ω)^k|≤(315/10000:ℝ)^k := by
  have ha : 0 < |Ω| := abs_pos.mpr hΩ
  have hq : 0 ≤ ξ / |Ω| := div_nonneg hξ.le ha.le
  have hprod:(9*|Ω|)*(ξ/|Ω|)=9*ξ:=by field_simp
  rw [abs_mul,abs_pow,abs_div,abs_of_pos hξ]
  calc
    _ ≤ (9*|Ω|)^k*(ξ/|Ω|)^k := mul_le_mul_of_nonneg_right hrow (pow_nonneg hq _)
    _ = ((9*|Ω|)*(ξ/|Ω|))^k := (mul_pow _ _ _).symm
    _ = (9*ξ)^k := by rw [hprod]
    _ ≤ (315/10000:ℝ)^k := pow_le_pow_left₀ (by positivity) (by linarith) _

def sixConeReq (ell:Fin 26→ℝ) (Ω ξ:ℝ) (j:Fin 26):ℝ :=
  ell j*(ξ/Ω)^(sixConeWeights.getD j.val 0)

theorem sixCone_required_all (ell:Fin 26→ℝ) (Ω ξ:ℝ)
    (hΩ:Ω≠0) (hξ:0<ξ) (hguard:ξ<(315/10000:ℝ)/9)
    (hrow:∀ j:Fin 26,|ell j|≤(9*|Ω|)^(sixConeWeights.getD j.val 0)) :
    ∀ j:Fin 26,|sixConeReq ell Ω ξ j|≤(315/10000:ℝ)^(sixConeWeights.getD j.val 0) :=
  fun j=>sixCone_required_row _ _ _ _ hΩ hξ hguard (hrow j)

/-- At a simultaneous fixed point these three equalities are the original
physical translated generator guards, with no genericity assumption. -/
theorem sixCone_exact_guards (ell:Fin 26→ℝ) (Ω ξ γ c:ℝ) (hΩ:Ω≠0)
    (hτ:ell 24=γ^2) (hκ:ell 25= -c*γ^2) :
    Ω*(ξ/Ω)=ξ ∧ sixConeReq ell Ω ξ 24=γ^2*(ξ/Ω)^3 ∧
      sixConeReq ell Ω ξ 25= -c*γ^2*(ξ/Ω)^4 := by
  constructor
  · field_simp
  constructor
  · rw [sixConeReq,hτ]
    rfl
  · rw [sixConeReq,hκ]
    rfl

#print axioms sixCone_required_all
#print axioms sixCone_exact_guards
end
end ChapterSixVolume
