module

public import LogRank.JadeMixed

/-! An ordinary square matrix represents the normalized two-slot reading. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jade

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
variable {Z : Type} [Fintype Z] {d k n s j N m : ℕ}
    {f u v : Coef Z d} {P H B C : Op Z d} {R L X η ξ t : ℝ}


def two (f : Coef Z d) : Op Z d := Matrix.of fun a b => (Jet.cut Z d *ᵥ f) (a,b)

def form (L : ℝ) (H : Op Z d) (f : Coef Z d) := L^2 • (Hᵀ * two f * H)

theorem two_apply (f x y : Coef Z d) :
    x ⬝ᵥ (two f *ᵥ y) = f ⬝ᵥ mix x y := by
  rw [mix,adjoint (Jet.cut Z d)ᵀ,transpose_transpose,dotProduct,dotProduct,Fintype.sum_prod_type]
  simp only [two,of_apply,mulVec,dotProduct,tens,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem form_apply (L : ℝ) (H : Op Z d) (f x y : Coef Z d) :
    x ⬝ᵥ (form L H f *ᵥ y) = L^2 * evaluate H f ![x,y] := by
  rw [form,smul_mulVec,dotProduct_smul,smul_eq_mul,← mulVec_mulVec,← mulVec_mulVec,
    adjoint,transpose_transpose,two_apply,evaluate,chain_step,chain_step,mixChain,mix_one]
  rfl

theorem form_entry (L : ℝ) (H : Op Z d) (f : Coef Z d) (a b : Key Z d) :
    form L H f a b = L^2 * read H f 2 ![a,b] := by
  have h := form_apply L H f (Pi.single a 1) (Pi.single b 1)
  rw [mulVec_single_one,single_dotProduct,one_mul,col_apply] at h
  rw [h,evaluate,Square.read]
  congr 3
  funext i
  fin_cases i <;> simp

theorem form_mass (L : ℝ) (H : Op Z d) (f : Coef Z d) :
    Angle.mass (form L H f) = L^(2*2) * en (read H f 2) := by
  rw [Angle.mass_sum,en_sum,← (finTwoArrowEquiv (Key Z d)).symm.sum_comp,Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by rw [form_entry,mul_pow,pow_mul]; rfl

end LogRank.Jade
