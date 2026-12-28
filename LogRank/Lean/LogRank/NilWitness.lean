module

public import LogRank.NilGenerate
public import LogRank.NilMoment

/-! An ordinary square that escapes every test up to a prescribed multiplicity, paired with a genuine moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open MvPolynomial
variable [DecidableEq Z]
open Jet Matrix
variable [Fintype Z] {u v f : Key Z d → ℝ}

theorem initial (S : Finset Z) (hS : S.card = 2^j) (hd : 2^j ≤ d) :
    ∃ f : Key Z d → ℝ, DegreeLE f (2^j) ∧ f (empty Z d) = 0 ∧
      reduce 1 (ordinary f) = reduce 1 (full S) ∧
      reduce (j+1) (ordinary f) ^ 2 = 0 ∧
      f ⬝ᵥ detector (Multiset.toFinsupp S.val) = 1 := by
  obtain ⟨P,⟨f,hf,h₀,rfl⟩,he,hp⟩ := generate j 2 (by decide) S hS hd
  rw [show j+2-1 = j+1 by omega] at hp
  refine ⟨f,hf,h₀,he,hp,?_⟩
  rw [detector_dot,reduce_coeff he (one_upper S),full_monomial,coeff_monomial,ite_eq_left rfl]

open Compression

omit [DecidableEq Z] in
theorem normalize (v : Key Z d → ℝ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ en (c • v) ≤ 1 := by
  have hh := en_nn v
  have he : 0 < 1+en v := by positivity
  refine ⟨(1+en v)⁻¹,by positivity,inv_le_one_of_one_le₀ (by linarith),?_⟩
  rw [Square.en_factor,inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  nlinarith [sq_nonneg (en v)]

theorem witness (S : Finset Z) (hS : S.card = 2^j) (hd : 2^j + 2^j ≤ d) :
    ∃ f v : Key Z d → ℝ, DegreeLE f (2^j) ∧ f (empty Z d) = 0 ∧
      en f ≤ 1 ∧ en v ≤ 1 ∧ Square.central v ∧ Bounded 1 v ∧
      0 < f ⬝ᵥ v ∧ reduce (j+1) (ordinary (concat f f)) = 0 := by
  obtain ⟨f,hf,h0,_,hp,he⟩ := initial S hS (by omega : 2^j ≤ d)
  let v := detector (d := d) (Multiset.toFinsupp S.val)
  obtain ⟨a,ha,_,h₁⟩ := normalize f
  obtain ⟨b,hb,_,h₂⟩ := normalize v
  have hm : DegreeLE (a • f) (2^j) := by
    intro i hi
    rw [Pi.smul_apply,hf i hi,smul_zero]
  refine ⟨a • f,b • v,hm,by rw [Pi.smul_apply,h0,smul_zero],h₁,h₂,?_,?_,?_,?_⟩
  · intro i l hil
    exact congrArg (b • ·) (detector_central _ i l hil)
  · intro i hi
    exact detector_bound (one_upper S) i (fun h => hi (by rw [Pi.smul_apply,show v i = 0 from h,smul_zero]))
  · change f ⬝ᵥ v = 1 at he
    rw [smul_dotProduct,dotProduct_smul,he,smul_eq_mul,smul_eq_mul,mul_one]
    exact mul_pos ha hb
  rw [ordinary_product hm hm hd,← sq,ordinary_smul,map_pow,map_mul,mul_pow,hp,mul_zero]

end LogRank.NilTest
