module

public import RA18.ExcessDrift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Independent price directions and rescaling the output tests to unit row energy. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

theorem injective (hm : Few T A w) : Function.Injective P.M.mulVec := by
  intro x y he
  rcases le_total (∑ i, x i) (∑ i, y i) with h|h
  · have hs : ∑ i, (x-y) i ≤ 0 := by simp [sum_sub_distrib,h]
    exact sub_eq_zero.mp (P.no_descent hm hs (by rw [mulVec_sub,he,sub_self];simp))
  have hs : ∑ i, (y-x) i ≤ 0 := by simp [sum_sub_distrib,h]
  exact (sub_eq_zero.mp (P.no_descent hm hs (by rw [mulVec_sub,he,sub_self];simp))).symm

theorem onto (hm : Few T A w) (hc : T.card ≤ Fintype.card ι) :
    Function.Surjective P.M.mulVecLin := by
  have hi : Function.Injective P.M.mulVecLin := P.injective hm
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hi) ?_
  rwa [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe]

theorem prices (hm : Few T A w) :
    ∃ p : ↥T → ℝ, (∀ S, 0 < p S) ∧ ∀ i, ∑ S, p S * P.F S i ^ 2 = 1 := by
  apply price_sum P.M
  intro v hs hn
  rw [P.no_descent hm hs hn,mulVec_zero]
  simp

include P in
theorem normalize (hm : Few T A w) :
    ∃ Q : Chart T A w, ∀ i, ∑ S, Q.F S i ^ 2 = 1 := by
  obtain ⟨p,hp,hs⟩ := P.prices hm
  let u := fun S => Real.sqrt (p S)
  have hu (S) : u S ^ 2 = p S := Real.sq_sqrt (hp S).le
  let hx : Chart T A w :=
    { F := of fun S i => u S * P.F S i
      C := of fun S i => u S * P.C S i
      support := fun S i hi => by simp [P.support S i hi]
      nz := fun S h => P.nz S (funext (fun i => (mul_eq_zero.mp
        (show u S * P.F S i = 0 from congrFun h i)).resolve_left
          (Real.sqrt_pos.mpr (hp S)).ne'))
      proj := fun S => by
        obtain ⟨x,hx⟩ := P.proj S
        refine ⟨u S • x,?_⟩
        rw [mulVec_smul,← hx]
        rfl
      orth := fun S x => by
        simp only [of_apply,← mul_sub,mul_assoc,← mul_sum,P.orth,mul_zero]
      energy := fun S => by
        simp only [sq,of_apply,mul_pow,← mul_sum]
        rw [show (∑ i, P.C S i ^ 2) = _ from P.energy S,mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      inside := fun S i h => by rw [of_apply,of_apply,P.inside S i h];ring }
  exact ⟨hx,fun i => by simpa only [hx,of_apply,mul_pow,hu] using hs i⟩

end Chart

end RA18.Weight.Excess
