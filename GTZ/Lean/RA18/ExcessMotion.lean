module

public import RA18.ExcessPrices
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Simultaneous rank-one motion of the ambient image and its dual witnesses. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

def bend (U : Matrix ι (Fin r) ℝ) (a u : ι → ℝ) :=
  (1 + a ⬝ᵥ u) • U - (vecMulVec a u) * U

theorem bend_zero (U : Matrix ι (Fin r) ℝ) (a : ι → ℝ) :
    bend U a 0 = U := by
  simp [bend]

namespace Chart
variable (P : Chart T A w)

def charge (a u d : ι → ℝ) (S : T) : ℝ :=
  ∑ i, (P.C S i - (P.B *ᵥ a) S * u i) ^ 2 / d i

def reprice (d v : ι → ℝ) (i : ι) := d i * v i

theorem orth_bend (a u : ι → ℝ) (S : T) (x : Fin r → ℝ) :
    ∑ i, (P.B S i + (P.B *ᵥ a) S * u i) * (bend (scaled A w) a u *ᵥ x) i = 0 := by
  let z := scaled A w *ᵥ x
  have hb : P.B S ⬝ᵥ z = 0 := P.orth S x
  have h : bend (scaled A w) a u *ᵥ x =
      (1+a ⬝ᵥ u) • z - (u ⬝ᵥ z) • a := by
    rw [bend,sub_mulVec,smul_mulVec,← mulVec_mulVec,vecMulVec_mulVec]
    ext i
    simp [z,mul_comm]
  rw [h]
  change (P.B S + (P.B S ⬝ᵥ a) • u) ⬝ᵥ ((1+a ⬝ᵥ u) • z - (u ⬝ᵥ z) • a) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,add_dotProduct,add_dotProduct,
    smul_dotProduct,smul_dotProduct,hb,dotProduct_comm u a]
  simp only [smul_eq_mul]
  ring

theorem bent_test (a u d v : ι → ℝ)
    (hv : P.M *ᵥ v = P.charge a u d) (hd : ∀ i, 0 < d i)
    (hp : ∀ i, 0 < reprice d v i) (S : T) :
    let H := scaled (bend (scaled A w) a u) d
    ∃ f c, Test (restore H (reprice d v)) (reprice d v) S.val f c := by
  let f := fun i => P.F S i / Real.sqrt (d i)
  let c := fun i => (P.C S i - (P.B *ᵥ a) S * u i) / Real.sqrt (d i)
  refine ⟨f,c,fun i hi => by simp [f,P.support S i hi],?_,?_,?_⟩
  · intro he
    apply P.nz
    funext i
    exact (div_eq_zero_iff.mp (show P.F S i / Real.sqrt (d i) = 0 from
      congrFun he i)).resolve_right (Real.sqrt_pos.mpr (hd i)).ne'
  · intro x
    rw [scaled_restore _ hp]
    refine Eq.trans ?_ (P.orth_bend a u S x)
    refine sum_congr rfl fun i _ => ?_
    rw [scaled_apply]
    change (P.F S i / _ - (P.C S i - _ * u i) / _) * _ =
      (P.F S i - P.C S i + _ * u i) * _
    have h := Real.sqrt_pos.mpr (hd i)
    field_simp
    ring
  · apply le_of_eq
    have hc : sq c = P.charge a u d S :=
      sum_congr rfl fun i _ => by simp only [c,div_pow,Real.sq_sqrt (hd i).le]
    rw [hc,← hv]
    refine sum_congr rfl fun i _ => ?_
    simp only [M,of_apply,f,reprice,div_pow,Real.sq_sqrt (hd i).le]
    field_simp [(hd i).ne']

end Chart

end RA18.Weight.Excess
