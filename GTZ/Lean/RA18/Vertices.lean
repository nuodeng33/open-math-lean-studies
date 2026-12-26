module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Support reduction in an affine slice of a finite real coordinate space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Finset
namespace RA18

variable {ι : Type*}

def Flat (S : (ι → ℝ) → Prop) : Prop :=
  ∀ x, S x → ∀ y, S y → ∀ t : ℝ, S (fun i => x i + t * (y i - x i))

/-- A feasible point uniquely determined by its zero coordinates. -/
def Basic (S : (ι → ℝ) → Prop) (x : ι → ℝ) : Prop :=
  S x ∧ ∀ y, S y → (∀ i, x i = 0 → y i = 0) → y = x

/-- The second point has the signs of the first, possibly with extra zeros. -/
def Aligned (x y : ι → ℝ) : Prop :=
  ∀ i, ∃ t : ℝ, 0 ≤ t ∧ y i = t * x i

theorem aligned_refl (x : ι → ℝ) : Aligned x x :=
  fun i => ⟨1,one_pos.le,(one_mul (x i)).symm⟩

theorem Aligned.trans {x y z : ι → ℝ} (h : Aligned x y) (g : Aligned y z) :
    Aligned x z := by
  intro i
  obtain ⟨a,ha,he⟩ := h i
  obtain ⟨b,hb,hf⟩ := g i
  exact ⟨b*a,mul_nonneg hb ha,by rw [hf,he,mul_assoc]⟩

theorem Aligned.zero {x y : ι → ℝ} (h : Aligned x y) (i : ι) (hx : x i = 0) :
    y i = 0 := by
  obtain ⟨t,_,ht⟩ := h i
  rw [ht,hx,mul_zero]

variable [Fintype ι]

def charge (p x : ι → ℝ) := ∑ i, p i * |x i|

def nz (x : ι → ℝ) : Finset ι := by
  classical
  exact univ.filter fun i => x i ≠ 0

@[simp] theorem mem_nz {x : ι → ℝ} {i : ι} : i ∈ nz x ↔ x i ≠ 0 := by
  classical
  simp [nz]

theorem finite_basic (S : (ι → ℝ) → Prop) : Finite {x // Basic S x} := by
  classical
  refine Finite.of_injective (fun x : {x // Basic S x} => nz x.val) ?_
  intro x y he
  apply Subtype.ext
  refine y.property.2 x.val x.property.1 fun i hi => ?_
  by_contra hx
  have hm : i ∈ nz x.val := mem_nz.mpr hx
  change nz x.val = nz y.val at he
  rw [he] at hm
  exact mem_nz.mp hm hi

private theorem orient (r c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hr : ∃ i, r i ≠ 0) :
    ∃ t : ℝ, (∃ i, t * r i < 0) ∧ ∑ i, c i * (t * r i) ≤ 0 := by
  by_cases hn : (∃ i, r i < 0) ∧ ∑ i, c i * r i ≤ 0
  · exact ⟨1,by simpa only [one_mul] using hn⟩
  have hp : ∃ i, 0 < r i := by
    by_contra! h
    obtain ⟨i,hi⟩ := hr
    exact hn ⟨⟨i,lt_of_le_of_ne (h i) hi⟩,sum_nonpos fun j _ =>
      mul_nonpos_of_nonneg_of_nonpos (hc j) (h j)⟩
  have hs : 0 ≤ ∑ i, c i * r i := by
    by_cases hex : ∃ i, r i < 0
    · exact (lt_of_not_ge fun hh => hn ⟨hex,hh⟩).le
    push Not at hex
    exact sum_nonneg fun i _ => mul_nonneg (hc i) (hex i)
  obtain ⟨i,hi⟩ := hp
  refine ⟨-1,⟨i,by simpa using hi⟩,?_⟩
  simpa only [neg_one_mul,mul_neg,sum_neg_distrib,neg_nonpos] using hs

private theorem shorter {S : (ι → ℝ) → Prop} (hs : Flat S) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) (hx : S x) (hb : ¬Basic S x) :
    ∃ z, S z ∧ Aligned x z ∧ charge p z ≤ charge p x ∧ (nz z).card < (nz x).card := by
  classical
  have ex : ∃ y, S y ∧ (∀ i, x i = 0 → y i = 0) ∧ y ≠ x := by
    by_contra! h
    exact hb ⟨hx,h⟩
  obtain ⟨y,hy,hz,hne⟩ := ex
  let r (i : ι) := (y i - x i) / x i
  have he (i : ι) : r i * x i = y i - x i := by
    by_cases hi : x i = 0
    · simp [hz i hi,hi]
    · exact div_mul_cancel₀ _ hi
  have hr : ∃ i, r i ≠ 0 := by
    by_contra! h
    apply hne
    ext i
    exact sub_eq_zero.mp (by rw [← he,h i,zero_mul])
  obtain ⟨t,⟨j,hj⟩,ht⟩ := orient r (fun i => p i * |x i|)
    (fun i => mul_nonneg (hp i) (abs_nonneg _)) hr
  obtain ⟨k,_,hk⟩ := univ.exists_min_image (fun i => t * r i) ⟨j,mem_univ j⟩
  have hneg : t * r k < 0 := (hk j (mem_univ _)).trans_lt hj
  let s := -(t * r k)⁻¹
  have hsp : 0 < s := neg_pos.mpr (inv_lt_zero.mpr hneg)
  have hsk : 1 + s * (t * r k) = 0 := by
    dsimp [s]
    rw [neg_mul,inv_mul_cancel₀ hneg.ne,add_neg_cancel]
  let z (i : ι) := (1 + s * (t * r i)) * x i
  have ha (i : ι) : 0 ≤ 1 + s * (t * r i) := by
    have := mul_le_mul_of_nonneg_left (hk i (mem_univ _)) hsp.le
    linarith
  have hz' : Aligned x z := fun i => ⟨_,ha i,rfl⟩
  refine ⟨z,?_,hz',?_,?_⟩
  · have eq : z = fun i => x i + (s*t)*(y i - x i) := by
      ext i
      dsimp only [z]
      rw [← he]
      ring
    rw [eq]
    exact hs x hx y hy _
  · have hc : charge p z = charge p x + s * ∑ i, p i * |x i| * (t * r i) := by
      unfold charge
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      dsimp only [z]
      rw [abs_mul,abs_of_nonneg (ha i)]
      ring
    rw [hc]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hsp.le ht)
  · apply card_lt_card
    refine ⟨fun i hi => mem_nz.mpr fun h => (mem_nz.mp hi) (hz'.zero i h),?_⟩
    intro h
    have hxk : x k ≠ 0 := by
      intro hk'
      simp [r,hk'] at hneg
    exact (mem_nz.mp (h (mem_nz.mpr hxk))) (by simp [z,hsk])

/-- A nonnegative linear combination of absolute values can be decreased to a
basic point without leaving the given closed orthant or introducing support. -/
theorem reduce {S : (ι → ℝ) → Prop} (hs : Flat S) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (x : ι → ℝ) (hx : S x) :
    ∃ z, Basic S z ∧ Aligned x z ∧ charge p z ≤ charge p x := by
  classical
  by_cases hb : Basic S x
  · exact ⟨x,hb,aligned_refl _,le_rfl⟩
  obtain ⟨y,hy,ha,hc,hlt⟩ := shorter hs p hp x hx hb
  obtain ⟨z,hz,haz,hcz⟩ := reduce hs p hp y hy
  exact ⟨z,hz,ha.trans haz,hcz.trans hc⟩
termination_by (nz x).card

end RA18
