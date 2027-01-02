module

public import LogRank.BrookGradWord

/-! Diagonal changes of variables in finite polynomial fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

def tintField (a : I → ℝ) (F : FieldOf I) : FieldOf I :=
  fun z => F (fun i => (a i : ℂ) * z i)

omit [Fintype I] in
theorem tint_add (a : I → ℝ) (F G : FieldOf I) :
    tintField a (F+G) = tintField a F + tintField a G := rfl

omit [Fintype I] in
theorem tint_mul (a : I → ℝ) (F G : FieldOf I) :
    tintField a (F*G) = tintField a F * tintField a G := rfl

omit [Fintype I] in
theorem tint_smul (a : I → ℝ) (c : ℂ) (F : FieldOf I) :
    tintField a (c • F) = c • tintField a F := rfl

omit [Fintype I] [Fintype J] in
theorem tint_sum (a : I → ℝ) (s : Finset J) (X : J → FieldOf I) :
    tintField a (∑ j ∈ s, X j) = ∑ j ∈ s, tintField a (X j) := by
  funext z
  simp only [tintField,Finset.sum_apply]

omit [Fintype I] in
theorem tint_one (F : FieldOf I) : tintField (fun _ => 1) F = F := by
  funext z
  simp [tintField]

omit [Fintype I] in
theorem tint_tint (a b : I → ℝ) (F : FieldOf I) :
    tintField a (tintField b F) = tintField (fun i => b i * a i) F := by
  funext z
  simp only [tintField,Complex.ofReal_mul,mul_assoc]

omit [Fintype I] in
theorem tint_var (a : I → ℝ) (i : I) :
    tintField a (variableAt i) = (a i:ℂ) • variableAt i := rfl

theorem within_tint (a : I → ℝ) (hf : Within k F) : Within k (tintField a F) := by
  refine hf.by_letter (fun n U => Within n (tintField a U)) ?_ ?_ ?_
  · exact fun n c => Within.const n c
  · exact fun _ _ h₁ h₂ => h₁.add h₂
  intro l U i _ hu
  rw [tint_mul,tint_var,Nat.add_comm]
  exact ((Within.var i).smul _).mul hu

theorem part_tint (a : I → ℝ) (i : I) (hf : Within k F) :
    part i (tintField a F) = (a i:ℂ) • tintField a (part i F) := by
  refine hf.by_letter (fun _ U => part i (tintField a U) =
    (a i:ℂ) • tintField a (part i U)) ?_ ?_ ?_
  · intro l c
    change part i (fun _ => (c:ℂ)) = _
    rw [part_const,show tintField a (0 : FieldOf I) = 0 from rfl,smul_zero]
  · intro l U V hu hv h₁ h₂
    rw [tint_add,part_add i (within_tint a hu) (within_tint a hv),h₁,h₂,
      part_add i hu hv,tint_add,smul_add]
  intro l U j hu h₁
  rw [tint_mul,tint_var,part_mul i ((Within.var j).smul _) (within_tint a hu),
    part_smul i (Within.var j),h₁,part_mul i (Within.var j) hu,part_variableAt]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl,smul_mul_assoc,one_mul,one_mul,tint_add,tint_mul,tint_var,
      smul_add,mul_smul_comm]
  rw [ite_eq_right h,smul_zero,zero_mul,zero_mul,zero_add,zero_add,
    tint_mul,tint_var,mul_smul_comm]

end LogRank.Celsius
