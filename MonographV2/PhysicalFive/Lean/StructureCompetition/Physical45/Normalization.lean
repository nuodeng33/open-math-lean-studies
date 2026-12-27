module

public import StructureCompetition.Physical45.Center

/-! NIL-PHYSICAL-44. Control the two highest ordinary rows under translation, scaling and arbitrary real perturbations. -/
@[expose] public section
namespace StructureCompetition.Physical45
open Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section

variable {a b c τ : ℝ} {p q t : ℝ[X]} {j : ℕ}

lemma top_pair {d : ℕ} (hp : p.natDegree ≤ d+1) (u : ℝ) :
    (taylor u p).coeff (d+1) = p.coeff (d+1) ∧
    (taylor u p).coeff d = p.coeff d + (↑d+1)*p.coeff (d+1)*u := by
  have h₁ : hasseDeriv (d+1) p = C (p.coeff (d+1)) := by
    ext j
    rw [hasseDeriv_coeff,coeff_C]
    by_cases h : j = 0
    · simp [h]
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+(d+1) by omega)]
    simp [h]
  have h₂ : hasseDeriv d p = C (p.coeff d) + C ((↑d+1)*p.coeff (d+1))*X := by
    ext j
    rw [hasseDeriv_coeff,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    by_cases h : j = 0
    · simp [h]
    by_cases h' : j = 1
    · subst j
      rw [add_comm 1 d,← Nat.choose_symm (show d ≤ d+1 by omega),show d+1-d=1 by omega]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+d by omega)]
    simp [h,h']
  simp [taylor_coeff,h₁,h₂]

lemma top_shift (hp : p.natDegree ≤ 44) (u : ℝ) :
    (taylor u p).coeff 44 = p.coeff 44 ∧
    (taylor u p).coeff 43 = p.coeff 43 + 44*p.coeff 44*u := by
  convert top_pair (d := 43) hp u using 3
  norm_num

def lead (P : Ambient) (r : ℝ) := 1+r*P 44

def shift (P : Ambient) (r : ℝ) := -P 43 / (44 * lead P r)

namespace Center
variable (y : Center)

def raw (P : Ambient) (r : ℝ) := y.origin + r • make P

def normalize (P : Ambient) (r : ℝ) :=
  (lead P r)⁻¹ • taylor (r*shift P r) (y.raw P r)

lemma raw_height (P : Ambient) (r : ℝ) : (y.raw P r).natDegree ≤ 44 :=
  (natDegree_add_le ..).trans (max_le y.origin_top.1.le
    ((natDegree_smul_le ..).trans (make_height P)))

lemma raw_top (P : Ambient) (r : ℝ) :
    (y.raw P r).coeff 44 = lead P r ∧ (y.raw P r).coeff 43 = r*P 43 := by
  have ht : (make P).coeff 44 = P 44 := make_get _ (44 : Fin 45)
  have hs : (make P).coeff 43 = P 43 := make_get _ (43 : Fin 45)
  simp [raw,smul_eq_C_mul,y.origin_high.1,y.origin_high.2,lead,ht,hs]

theorem normalized (P : Ambient) (r : ℝ) (hl : lead P r ≠ 0) :
    (y.normalize P r).natDegree ≤ 44 ∧
    (y.normalize P r).coeff 44 = 1 ∧ (y.normalize P r).coeff 43 = 0 := by
  refine ⟨(natDegree_smul_le ..).trans ((natDegree_taylor ..).trans_le (y.raw_height P r)),?_⟩
  obtain ⟨h,k⟩ := top_shift (y.raw_height P r) (r*shift P r)
  rw [normalize,smul_eq_C_mul,coeff_C_mul,h,coeff_C_mul,k,(y.raw_top P r).1,
    (y.raw_top P r).2,inv_mul_cancel₀ hl]
  refine ⟨rfl,?_⟩
  rw [shift]
  field_simp
  ring

end Center

end
end StructureCompetition.Physical45
