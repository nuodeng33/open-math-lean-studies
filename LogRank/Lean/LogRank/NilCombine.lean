module

public import LogRank.NilPath

/-! Subtracting the value on a repeated letter makes the product law exact on the two-point domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix MvPolynomial
variable [Fintype Z]

variable {S A B : Finset Z} {f g : ℝ → Key Z d → ℝ}

def combine (k : ℕ) (t : ℝ) (f g : ℝ → Key Z d → ℝ) (τ : ℝ) :=
  (1-t)⁻¹ • concat ((-t) • g τ + f τ) (f τ + g τ - τ^k • Jet.one Z d)

omit [Fintype Z] in
theorem two_deg {p q : Key Z d → ℝ} (hp : DegreeLE p k) (hq : DegreeLE q k) (a c : ℝ) :
    DegreeLE (a • q + p) k ∧ DegreeLE (p + q - c • Jet.one Z d) k := by
  constructor
  · intro i hi
    simp [hp i hi,hq i hi]
  intro i hi
  simp [hp i hi,hq i hi,degreeLE_one Z d i (by omega)]

theorem combine_at_zero (hf : PathFit d k A f) (hg : PathFit d k B g)
    (h : k+k ≤ d) (hk : 0 < k) (t : ℝ) :
    ordinary (combine k t f g 0) = joinPair C t (ordinary (f 0)) (ordinary (g 0)) := by
  obtain ⟨h₁,h₂⟩ := two_deg (hf.2.1 0) (hg.2.1 0) (-t) ((0:ℝ)^k)
  unfold combine
  rw [ordinary_smul,ordinary_product h₁ h₂ h,zero_pow hk.ne',zero_smul,sub_zero]
  have he (p q : Key Z d → ℝ) : ordinary (p+q) = ordinary p + ordinary q := by
    apply MvPolynomial.funext
    intro z
    rw [map_add,ordinary_eval,ordinary_eval,ordinary_eval,dotProduct_add]
  rw [he,he,ordinary_smul]
  rfl

theorem combine_fits (hf : PathFit d k A f) (hg : PathFit d k B g)
    (h : k+k ≤ d) (hA : A.card = k) (hB : B.card = k)
    (hs : ∀ x : Z → ℝ, (∏ i ∈ S, x i) = (∏ i ∈ A, x i) * ∏ i ∈ B, x i)
    {t : ℝ} (ht : t < 1) : PathFit d (k+k) S (combine k t f g) := by
  have he (τ : ℝ) := two_deg (hf.2.1 τ) (hg.2.1 τ) (-t) (τ^k)
  refine ⟨?_,?_,?_,?_⟩
  · have h₁ : Continuous (fun τ => (-t) • g τ + f τ) :=
      (hg.1.const_smul (-t)).add hf.1
    have h₂ : Continuous (fun τ : ℝ => f τ + g τ - τ^k • Jet.one Z d) :=
      (hf.1.add hg.1).sub ((continuous_id.pow k).smul (continuous_const (y := Jet.one Z d)))
    exact (continuous_concat h₁ h₂).const_smul ((1-t)⁻¹)
  · intro τ i hi
    rw [combine,Pi.smul_apply,((he τ).1.concat (he τ).2) i hi,smul_zero]
  · intro τ
    rw [combine,Pi.smul_apply,Square.concat_nil,Pi.add_apply,Pi.smul_apply,hg.2.2.1,hf.2.2.1,
      smul_zero,add_zero,zero_mul,smul_zero]
  intro τ x hx
  have hone : Jet.eval x ⬝ᵥ Jet.one Z d = 1 := by rw [dotProduct_comm,one_dot,eval_empty]
  have ha := prod_rule hx A
  have hb := prod_rule hx B
  rw [hA] at ha
  rw [hB] at hb
  rw [combine,dotProduct_smul,concat_eval x (he τ).1 (he τ).2 h,dotProduct_add,
    dotProduct_smul,dotProduct_sub,dotProduct_add,dotProduct_smul,hone,hf.2.2.2 τ x hx,
    hg.2.2.2 τ x hx,hs,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one]
  exact cross_rule _ ht ha hb

end LogRank.NilTest
