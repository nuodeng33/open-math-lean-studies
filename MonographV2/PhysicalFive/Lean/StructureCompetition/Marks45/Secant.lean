module

public import StructureCompetition.Marks45.Affine

/-!
# Two-point recovery of the full physical factors

NIL-PHYSICAL-44.md §1. The identities hold for arbitrary real
polynomials. Only the difference q − p is inverted, so either one of
the reciprocal positions may vanish.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def secant (a v : ℝ) (f g : ℝ[X]) := g+C v*(f+C a*g)

def slope (p q : ℝ) (u v : ℝ[X]) := C (q-p)⁻¹*(v-u)
def intercept (p q : ℝ) (u v : ℝ[X]) := u-C p*slope p q u v
def high (a p q : ℝ) (u v : ℝ[X]) := slope p q u v-C a*intercept p q u v

variable {p q : ℝ} {f g u v : ℝ[X]} {R : Reg}

theorem recover_factors (h : p ≠ q) (a : ℝ) (f g : ℝ[X]) :
    high a p q (secant a p f g) (secant a q f g) = f ∧
    intercept p q (secant a p f g) (secant a q f g) = g := by
  have hs : slope p q (secant a p f g) (secant a q f g) = f+C a*g := by
    rw [slope,secant,secant,add_sub_add_left_eq_sub,← sub_mul,← map_sub,← mul_assoc,
      ← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr h.symm),map_one,one_mul]
  have hi : intercept p q (secant a p f g) (secant a q f g) = g := by
    rw [intercept,hs,secant,add_sub_cancel_right]
  exact ⟨by rw [high,hs,hi,add_sub_cancel_right],hi⟩

theorem secant_mem (hf : f ∈ R) (hg : g ∈ R) (a p : ℝ) :
    secant a p f g ∈ R :=
  R.add_mem hg (mul_C_mem _ (R.add_mem hf (mul_C_mem _ hg)))

theorem factors_mem {a : ℝ} (h : p ≠ q)
    (hu : secant a p f g ∈ R) (hv : secant a q f g ∈ R) : f ∈ R ∧ g ∈ R := by
  have hs : slope p q (secant a p f g) (secant a q f g) ∈ R :=
    mul_C_mem _ (R.sub_mem hv hu)
  have hi : intercept p q (secant a p f g) (secant a q f g) ∈ R :=
    R.sub_mem hu (mul_C_mem _ hs)
  have hh : high a p q (secant a p f g) (secant a q f g) ∈ R :=
    R.sub_mem hs (mul_C_mem _ hi)
  obtain ⟨he,hj⟩ := recover_factors h a f g
  exact ⟨he ▸ hh,hj ▸ hi⟩

theorem physical_recovery (t U : ℝ[X]) {z : Chart}
    (h : p ≠ q) (hp : root z p) (hq : root z q) :
    high (z.1 8) p q (V t U z p) (V t U z q) = F t U z ∧
    intercept p q (V t U z p) (V t U z q) = G t U z := by
  rw [at_position t U hp,at_position t U hq]
  exact recover_factors h _ _ _

end
end StructureCompetition.Marks45
