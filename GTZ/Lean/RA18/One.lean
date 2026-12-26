module

public import RA18.Dual
public import RA18.Prices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Weighted interpolation on a real one-dimensional quotient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RA18
variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} (f : V →ₗ[ℝ] ℝ)

/-- The quadratic cost of a normalized representative. -/
def energy (w x : ι → ℝ) := ∑ i, w i * x i ^ 2

private theorem price_certificate (hX : ∃ x, Slice f x) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ℝ) (hl : ∀ x, Basic (Slice f) x → h ≤ energy w x) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ (∀ x, Slice f x → h ≤ charge p x) ∧
      ∀ i, p i = 0 ∨ ∃ x, Slice f x ∧ p i ≤ w i * |x i| ∧ charge p x = h := by
  classical
  let K := {x // Basic (Slice f) x}
  let _ : Finite K := finite_basic (Slice f)
  let _ : Fintype K := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := hX
  obtain ⟨z,hz,-⟩ := reduce (flat_slice f) 0 (fun _ => le_rfl) u hu
  let _ : Nonempty K := ⟨⟨z,hz⟩⟩
  let a (j : K) (i : ι) := |j.val i|
  let b (j : K) (i : ι) := w i * a j i
  have hcost (j : K) : h ≤ ∑ i, b j i * a j i := by
    simpa only [energy,b,a,mul_assoc,← sq,sq_abs] using hl j.val j.property
  obtain ⟨p,hp,hpay,hcap⟩ := Prices.simultaneous a b (fun _ => h)
    (fun _ _ => abs_nonneg _) (fun j i => mul_nonneg (hw i) (abs_nonneg _)) hcost
  refine ⟨p,hp,fun x hx => ?_,fun i => ?_⟩
  · obtain ⟨v,hv,_,hd⟩ := reduce (flat_slice f) p hp x hx
    exact (hpay ⟨v,hv⟩).trans hd
  · rcases hcap i with hi | ⟨j,hj,hc⟩
    · exact Or.inl hi
    · exact Or.inr ⟨j.val,j.property.1,hj,hc⟩

private theorem contact {p x y : ι → ℝ} {h : ℝ} (hh : 0 < h)
    (hy : Reps f y) (hd : ∀ i, h * |y i| ≤ p i) (hx : Slice f x)
    (he : charge p x = h) (i : ι) : 0 ≤ x i * y i := by
  have hu (j : ι) : h * (x j * y j) ≤ p j * |x j| := by
    calc
      _ ≤ h * |x j * y j| := mul_le_mul_of_nonneg_left (le_abs_self _) hh.le
      _ = h * |y j| * |x j| := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hd j) (abs_nonneg _)
  have hv : (∑ j, h * (x j * y j)) = ∑ j, p j * |x j| := by
    rw [← mul_sum,pair_one f hx hy,mul_one]
    exact he.symm
  have hi := (sum_eq_sum_iff_of_le fun j _ => hu j).mp hv i (mem_univ i)
  have hp : 0 ≤ p i := (mul_nonneg hh.le (abs_nonneg _)).trans (hd i)
  exact nonneg_of_mul_nonneg_right (hi.symm ▸ mul_nonneg hp (abs_nonneg (x i))) hh

private theorem coordinate_bound {p w y z : ι → ℝ} {h : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hh : 0 < h) (hy : Reps f y) (hd : ∀ i, h * |y i| ≤ p i)
    (hall : ∀ i, p i = 0 ∨ ∃ x, Slice f x ∧ p i ≤ w i * |x i| ∧ charge p x = h)
    (hz : Reps f z) (ha : Aligned y z) (i : ι) :
    |z i| ≤ w i / p i := by
  rcases hall i with hi | ⟨x,hx,hi,he⟩
  · have hzero : y i = 0 := by
      by_contra hn
      exact (mul_pos hh (abs_pos.mpr hn)).not_ge ((hd i).trans_eq hi)
    simp [hi,ha.zero i hzero]
  have hn (j : ι) : 0 ≤ x j * z j := by
    obtain ⟨t,ht,he'⟩ := ha j
    rw [he', mul_left_comm]
    exact mul_nonneg ht (contact f hh hy hd hx he j)
  have hm : |x i| * |z i| ≤ 1 := by
    rw [← abs_mul,abs_of_nonneg (hn i),← pair_one f hx hz]
    exact single_le_sum (fun j _ => hn j) (mem_univ i)
  have hpi : 0 ≤ p i := (mul_nonneg hh.le (abs_nonneg _)).trans (hd i)
  rcases hpi.eq_or_lt with h0 | h0
  · have hzero : y i = 0 := by
      by_contra ne
      exact (mul_pos hh (abs_pos.mpr ne)).not_ge ((hd i).trans_eq h0.symm)
    simp [← h0,ha.zero i hzero]
  rw [le_div_iff₀ h0, mul_comm]
  exact (mul_le_mul_of_nonneg_right hi (abs_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_of_le_one_right (hw i) hm)

/-- If every basic point of the affine slice costs at least h, one basic
coefficient representation has squared length at most the weight sum over h. -/
theorem one_direction (hX : ∃ x, Slice f x) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ℝ) (hh : 0 < h)
    (hl : ∀ x, Basic (Slice f) x → h ≤ energy w x) :
    ∃ z, Basic (Reps f) z ∧ h * (∑ i, z i ^ 2) ≤ ∑ i, w i := by
  obtain ⟨p,hp,hc,ht⟩ := price_certificate f hX w hw h hl
  obtain ⟨y,hy,hd⟩ := dominated_rep f hp hh hc
  let c (i : ι) := w i / p i
  have hc' (i : ι) : 0 ≤ c i := div_nonneg (hw i) (hp i)
  obtain ⟨z,hz,ha,hsmall⟩ := reduce (flat_reps f) c hc' y hy
  have hsq : ∑ i, z i ^ 2 ≤ charge c z := by
    refine sum_le_sum fun i _ => ?_
    have hb := coordinate_bound f hw hh hy hd ht hz.1 ha i
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  refine ⟨z,hz,(mul_le_mul_of_nonneg_left (hsq.trans hsmall) hh.le).trans ?_⟩
  unfold charge
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  change h * (w i / p i * |y i|) ≤ w i
  rcases (hp i).eq_or_lt with hi | hi
  · simpa [← hi] using hw i
  · calc
      _ = w i / p i * (h * |y i|) := by ring
      _ ≤ w i / p i * p i := mul_le_mul_of_nonneg_left (hd i) (hc' i)
      _ = w i := div_mul_cancel₀ _ hi.ne'

end RA18
