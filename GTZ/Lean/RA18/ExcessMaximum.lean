module

public import RA18.ExcessQuadratic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Every active coordinate attains the same maximum in a concave quadratic problem. -/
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

def sample (J : T) (i : ι) : ι → ℝ := Pi.single i (P.F J i)
def score (J : T) (a : ι → ℝ) := 2 * (P.B *ᵥ a) J - sq (P.B *ᵥ a)

theorem sample_apply (J : T) (i : ι) (S : T) :
    (P.B *ᵥ P.sample J i) S = P.B S i * P.F J i := by
  rw [sample,mulVec_single]
  rfl

theorem attained (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) (i : ι) : P.score J (P.sample J i) = P.value J i := by
  simp only [score,sq,P.sample_apply,mul_pow,← sum_mul,P.mass_b hm hc hn,value]
  by_cases h : P.F J i = 0
  · simp [h]
  rw [P.bon J i h]
  ring

theorem price_pos (hm : Few T A w) (J : T) {i : ι} (h : P.F J i ≠ 0) :
    0 < P.price J i := mul_pos (hm.pos i) (sq_pos_of_ne_zero h)

theorem propagate (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) (a : ι → ℝ)
    (he : ∀ j, P.value J j ≤ P.score J a) {i : ι} (h : P.F J i ≠ 0) :
    P.score J a = P.value J i := by
  have hs (j) : P.price J j * (P.value J j - P.score J a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hm.pos j).le (sq_nonneg _)) (sub_nonpos.mpr (he j))
  have hh : 0 ≤ ∑ j, P.price J j * (P.value J j - P.score J a) := P.bound hm hc hn J a
  have hz := (sum_eq_zero_iff_of_nonpos (fun j _ => hs j)).mp
    (le_antisymm (sum_nonpos (fun j _ => hs j)) hh) _ (mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (P.price_pos hm J h).ne')).symm

theorem highest (hm : Few T A w) (hc : T.card ≤ Fintype.card ι)
    (hn : P.Unit) (J : T) {i : ι} (h : P.F J i ≠ 0) (a : ι → ℝ) :
    P.score J a ≤ P.value J i := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (P.value J) ⟨i,mem_univ i⟩
  have he (k) : P.value J k ≤ P.score J (P.sample J j) := by
    rw [P.attained hm hc hn J j]
    exact hj k (mem_univ _)
  have hi := P.propagate hm hc hn J _ he h
  by_contra! hf
  have hh (k) := (he k).trans (hi.le.trans hf.le)
  exact hf.ne' (P.propagate hm hc hn J a hh h)

end Chart

end RA18.Weight.Excess
