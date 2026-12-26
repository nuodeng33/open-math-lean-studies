module

public import RA18.Vertices
public import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A support functional on an affine section and its coordinate bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RA18

variable {ι : Type*} {V : Submodule ℝ (ι → ℝ)} (f : V →ₗ[ℝ] ℝ)

def Slice (x : ι → ℝ) : Prop := ∃ hx : x ∈ V, f ⟨x,hx⟩ = 1

theorem flat_slice : Flat (Slice f) := by
  rintro x ⟨hx,he⟩ y ⟨hy,hf⟩ t
  refine ⟨V.add_mem hx (V.smul_mem t (V.sub_mem hy hx)),?_⟩
  change f (⟨x,hx⟩ + t • ((⟨y,hy⟩ : V) - ⟨x,hx⟩)) = 1
  simp [he,hf]

variable [Fintype ι]

/-- All coefficient representations of the same linear functional on the subspace. -/
def Reps (y : ι → ℝ) : Prop := ∀ x : V, ∑ i, (x.val i) * y i = f x

theorem flat_reps : Flat (Reps f) := by
  intro x hx y hy t u
  change ∑ i, u.val i * (x i + t * (y i - x i)) = _
  calc
    _ = (∑ i, u.val i * x i) + t * ((∑ i, u.val i * y i) - ∑ i, u.val i * x i) := by
      rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [hx u,hy u]; ring

theorem pair_one {x y : ι → ℝ} (hx : Slice f x) (hy : Reps f y) :
    ∑ i, x i * y i = 1 := by
  obtain ⟨hm,he⟩ := hx
  exact (hy ⟨x,hm⟩).trans he

theorem charge_scale (p x : ι → ℝ) {t : ℝ} (ht : 0 < t) :
    charge p (t • x) = t * charge p x := by
  unfold charge
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht]
  ring

theorem charge_nonneg (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) :
    0 ≤ charge p x := sum_nonneg fun i _ => mul_nonneg (hp i) (abs_nonneg _)

theorem charge_triangle (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (x y : ι → ℝ) :
    charge p (x + y) ≤ charge p x + charge p y := by
  unfold charge
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_add,Pi.add_apply]
  exact mul_le_mul_of_nonneg_left (abs_add_le ..) (hp i)

private theorem price_dominated {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {h : ℝ}
    (hh : 0 < h) (hc : ∀ x, Slice f x → h ≤ charge p x) (x : V) :
    h * f x ≤ charge p x.val := by
  rcases le_or_gt (f x) 0 with hx | hx
  · exact (mul_nonpos_of_nonneg_of_nonpos hh.le hx).trans (charge_nonneg _ hp _)
  have hy : Slice f ((f x)⁻¹ • x.val) := by
    refine ⟨V.smul_mem _ x.property,?_⟩
    change f ((f x)⁻¹ • x) = 1
    rw [map_smul, smul_eq_mul,inv_mul_cancel₀ hx.ne']
  have hl := hc _ hy
  rw [charge_scale _ _ (inv_pos.mpr hx), inv_mul_eq_div] at hl
  exact (le_div_iff₀ hx).mp hl

/-- A lower bound for a weighted absolute value cost gives a point in the
dual affine slice whose absolute coordinates are bounded by the same prices. -/
theorem dominated_rep {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) {h : ℝ}
    (hh : 0 < h) (hc : ∀ x, Slice f x → h ≤ charge p x) :
    ∃ y, Reps f y ∧ ∀ i, h * |y i| ≤ p i := by
  classical
  obtain ⟨g,hg,hl⟩ := exists_extension_of_le_sublinear ⟨V,h • f⟩ (charge p)
    (fun _ ht x => charge_scale p x ht) (charge_triangle p hp)
    (price_dominated f hp hh hc)
  let e (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0
  have hg' (x : V) : g x.val = h * f x := hg x
  refine ⟨fun i => g (e i) / h,?_,?_⟩
  · intro x
    have he : ∑ i, (x.val i) • e i = x.val := by
      ext j
      simp [e, mul_ite]
    have hsum := congrArg g he
    rw [map_sum,hg'] at hsum
    simp only [map_smul,smul_eq_mul] at hsum
    simp only [div_eq_mul_inv,← mul_assoc]
    rw [← sum_mul,hsum,mul_comm h,mul_assoc,mul_inv_cancel₀ hh.ne',mul_one]
  · intro i
    have hu : charge p (e i) = p i := by
      simp [charge,e,apply_ite abs,mul_ite]
    have hu' : charge p (-e i) = p i := by
      simpa only [charge,Pi.neg_apply,abs_neg] using hu
    have hneg := hl (-e i)
    rw [map_neg,hu'] at hneg
    have hpos := (hl (e i)).trans_eq hu
    rw [abs_div,abs_of_pos hh,mul_div_cancel₀ _ hh.ne']
    exact abs_le.mpr ⟨by linarith,hpos⟩

end RA18
