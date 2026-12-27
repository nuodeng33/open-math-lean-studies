module

public import RA18.JointPrices
public import RA18.SparseUniversalPlane
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reading the joint certificate on arbitrary row blocks. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

abbrev Tests (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) := ↥(tightSets A w)

structure Data (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) where
  hm : Minimum A w
  budget : ∑ i, w i < 1
  z : Tests A w → Fin r → ℝ
  null : ∀ S, gap A w S.val (z S) = 0
  p : Tests A w → ℝ
  cert : Joint.Certificate A w z p

theorem exists_data (hm : Minimum A w) (ht : ∑ i, w i < 1) : Nonempty (Data A w) := by
  have he (S : Tests A w) : ∃ x, x ≠ 0 ∧ gap A w S.val x = 0 := by
    obtain ⟨hc,h⟩ := mem_tight.mp S.property
    obtain ⟨x,hx,hg⟩ := hm.lost S.val hc
    exact ⟨x,hx,le_antisymm hg (sub_nonneg.mpr (h x))⟩
  choose z hz using he
  obtain ⟨p,hp⟩ := Joint.certificate hm hz
  exact ⟨hm,ht,z,fun S => (hz S).2,p,hp⟩

namespace Data
variable (Q : Data A w)

def val (i : ι) (S : Tests A w) := (A *ᵥ Q.z S) i
def dev (i : ι) (S : Tests A w) := Joint.select S.val w i * Q.val i S
def b (i : ι) (S : Tests A w) := Q.dev i S / Real.sqrt (w i)
def q (i : ι) (S : Tests A w) := Q.dev i S / Real.sqrt (1-w i)
def pay (i : ι) (S : Tests A w) := Q.b i S + Real.sqrt (w i) * Q.val i S

theorem pay_zero {S : Tests A w} {i : ι} (hi : i ∉ S.val) : Q.pay i S = 0 := by
  have h := Q.hm.pos i
  have hp := Real.sqrt_pos.mpr h
  have hh : Joint.select S.val w i = -w i := by simp [Joint.select,hi]
  rw [pay,b,dev,hh]
  field_simp
  rw [Real.sq_sqrt h.le]
  ring

theorem centered (i k : ι) :
    ∑ S, Q.p S * (Q.dev i S * Q.val k S) = 0 := by
  have hs := congrArg (fun a : Fin r → ℝ => A k ⬝ᵥ a)
    (show (fun j => ∑ S, Q.p S * (Q.dev i S * Q.z S j)) = 0 from
      funext (Q.cert.balance i))
  rw [dotProduct_zero] at hs
  refine Eq.trans ?_ hs
  unfold val
  simp only [mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun S _ => by ring

theorem variance (i : ι) : ∑ S, Q.p S * (Q.dev i S)^2 = w i * (1-w i) := by
  have he : (∑ S, Q.p S * (Q.dev i S)^2) =
      (1-2*w i) * (∑ S, Q.p S * (Q.dev i S * Q.val i S)) +
        w i * (1-w i) * (∑ S, Q.p S * (Q.val i S)^2) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun S _ => ?_
    unfold dev Joint.select
    split <;> ring
  rw [he,Q.centered,show (∑ S, Q.p S * (Q.val i S)^2) = 1 from Q.cert.unit i,
    mul_one,mul_zero,zero_add]

theorem b_sq (i : ι) : ∑ S, Q.p S * (Q.b i S)^2 = 1-w i := by
  have hp := Q.hm.pos i
  simp only [b,div_pow,Real.sq_sqrt hp.le,← mul_div_assoc,← sum_div,Q.variance]
  field_simp

theorem q_sq (i : ι) : ∑ S, Q.p S * (Q.q i S)^2 = w i := by
  have hp := sub_pos.mpr (below_one Q.hm.pos Q.budget i)
  simp only [q,div_pow,Real.sq_sqrt hp.le,← mul_div_assoc,← sum_div,Q.variance]
  field_simp

theorem pay_sq (i : ι) : ∑ S, Q.p S * (Q.pay i S)^2 = 1 := by
  have hp := Q.hm.pos i
  have hr := Real.sqrt_pos.mpr hp
  have he (S) : Q.p S * (Q.pay i S)^2 =
      Q.p S * (Q.b i S)^2 + 2 * (Q.p S * (Q.dev i S * Q.val i S)) +
        w i * (Q.p S * (Q.val i S)^2) := by
    rw [pay,add_sq,mul_pow,Real.sq_sqrt hp.le,b]
    field_simp
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,Q.b_sq,Q.centered,
    show (∑ S, Q.p S * (Q.val i S)^2) = 1 from Q.cert.unit i]
  ring

theorem witness (S : Tests A w) (y : Fin r → ℝ) :
    ∑ i, Q.dev i S * (A *ᵥ y) i = 0 := by
  have hx := Q.null S
  have hh := gap_translate (fun z => sub_nonneg.mpr ((mem_tight.mp S.property).2 z)) hx y 1
  rw [one_smul] at hh
  have he : 2 * (∑ i, Q.dev i S * (A *ᵥ y) i) =
      gap A w S.val (y+Q.z S) - gap A w S.val y - gap A w S.val (Q.z S) := by
    simp only [dev,val,Joint.gap_as_sum,mulVec_add,Pi.add_apply,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  linarith only [he,hx,hh]

end Data

end RA18.Weight.Universal
