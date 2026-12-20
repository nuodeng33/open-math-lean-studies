module

public import RationalExp

@[expose] public section

/-! Executable rational boxes. A box used as an enclosure must contain a
real value; malformed boxes cannot satisfy Holds. The separate Narrows
relation treats changing inputs and simultaneous increases in precision. -/
open Filter
open scoped Topology
namespace MAIS.CoinLine.Cert

structure Box where
  l : ℚ
  r : ℚ
deriving Repr

namespace Box
def const (q : ℚ) : Box := ⟨q,q⟩
def plus (a b : Box) : Box := ⟨a.l + b.l,a.r + b.r⟩
def size (a : Box) : ℚ := max |a.l| |a.r|
def err (a b : Box) : ℚ := (a.r - a.l) * size b + |a.l| * (b.r-b.l)
def times (a b : Box) : Box := ⟨a.l*b.l - err a b,a.l*b.l + err a b⟩
def relu (a : Box) : Box := ⟨max a.l 0,max a.r 0⟩
def logi (n : ℕ) (a : Box) : Box := ⟨floorRes n a.r,ceilRes n a.l⟩
def sum {ι : Type*} (s : Finset ι) (f : ι → Box) : Box :=
  ⟨∑ i ∈ s, (f i).l, ∑ i ∈ s, (f i).r⟩

def Holds (a : Box) (x : ℝ) : Prop := a.l ≤ x ∧ x ≤ a.r
def Narrows (a : ℕ → Box) (x : ℝ) : Prop :=
  Tendsto (fun n => ((a n).l : ℝ)) atTop (𝓝 x) ∧
  Tendsto (fun n => ((a n).r : ℝ)) atTop (𝓝 x)

variable {a b : Box} {x y : ℝ} {u v : ℕ → Box}

theorem holds_const (q : ℚ) : (const q).Holds q := ⟨le_rfl,le_rfl⟩
theorem narrows_const (q : ℚ) : Narrows (fun _ => const q) q :=
  ⟨tendsto_const_nhds,tendsto_const_nhds⟩

theorem Holds.plus (hx : a.Holds x) (hy : b.Holds y) : (a.plus b).Holds (x+y) := by
  simp only [Holds, Box.plus, Rat.cast_add]
  exact ⟨add_le_add hx.1 hy.1,add_le_add hx.2 hy.2⟩

theorem Narrows.plus (hu : Narrows u x) (hv : Narrows v y) :
    Narrows (fun n => (u n).plus (v n)) (x+y) := by
  simp only [Narrows, Box.plus, Rat.cast_add]
  exact ⟨hu.1.add hv.1,hu.2.add hv.2⟩

theorem Holds.size (hx : a.Holds x) : |x| ≤ (a.size : ℝ) := by
  simp only [Box.size]
  push_cast
  apply abs_le.mpr
  constructor
  · exact le_trans (neg_le_neg (le_max_left _ _)) ((neg_abs_le _).trans hx.1)
  · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

theorem Narrows.size (hu : Narrows u x) :
    Tendsto (fun n => ((u n).size : ℝ)) atTop (𝓝 |x|) := by
  simpa [Box.size] using hu.1.abs.max hu.2.abs

theorem Holds.width (hx : a.Holds x) : |x - a.l| ≤ (a.r : ℝ) - a.l := by
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
  exact sub_le_sub hx.2 le_rfl

theorem Holds.times (hx : a.Holds x) (hy : b.Holds y) : (a.times b).Holds (x*y) := by
  have he : |x*y - a.l*b.l| ≤ (err a b : ℝ) := by
    rw [show x*y - a.l*b.l = (x-a.l)*y + a.l*(y-b.l) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,err]
    push_cast
    exact add_le_add
      (mul_le_mul hx.width hy.size (abs_nonneg y) ((abs_nonneg _).trans hx.width))
      (mul_le_mul_of_nonneg_left hy.width (abs_nonneg _))
  have h := abs_le.mp he
  simp only [Holds,Box.times,Rat.cast_sub,Rat.cast_add,Rat.cast_mul]
  constructor <;> linarith only [h.1,h.2]

theorem Narrows.times (hu : Narrows u x) (hv : Narrows v y) :
    Narrows (fun n => (u n).times (v n)) (x*y) := by
  have he : Tendsto (fun n => (err (u n) (v n) : ℝ)) atTop (𝓝 0) := by
    simpa [err,Box.size] using
      ((hu.2.sub hu.1).mul hv.size).add (hu.1.abs.mul (hv.2.sub hv.1))
  have h := hu.1.mul hv.1
  simpa [Narrows,Box.times] using And.intro (h.sub he) (h.add he)

theorem Holds.relu (hx : a.Holds x) : a.relu.Holds (max x 0) := by
  unfold Holds Box.relu
  push_cast
  exact ⟨max_le_max hx.1 le_rfl,max_le_max hx.2 le_rfl⟩

theorem Narrows.relu (hu : Narrows u x) :
    Narrows (fun n => (u n).relu) (max x 0) := by
  unfold Narrows Box.relu
  push_cast
  exact ⟨hu.1.max tendsto_const_nhds,hu.2.max tendsto_const_nhds⟩

theorem Holds.logi (hx : a.Holds x) (n : ℕ) : (a.logi n).Holds (Smooth.residual x) :=
  ⟨floorRes_sound n hx.2,ceilRes_sound n hx.1⟩

theorem Narrows.logi (hu : Narrows u x) :
    Narrows (fun n => (u n).logi n) (Smooth.residual x) :=
  ⟨floorRes_limit hu.2,ceilRes_limit hu.1⟩

theorem holds_sum {ι : Type*} (s : Finset ι) {f : ι → Box} {g : ι → ℝ}
    (h : ∀ i ∈ s, (f i).Holds (g i)) : (sum s f).Holds (∑ i ∈ s, g i) := by
  simp only [Holds,sum,Rat.cast_sum]
  exact ⟨Finset.sum_le_sum (fun i hi => (h i hi).1), Finset.sum_le_sum (fun i hi => (h i hi).2)⟩

theorem narrows_sum {ι : Type*} (s : Finset ι) {f : ℕ → ι → Box} {g : ι → ℝ}
    (h : ∀ i ∈ s, Narrows (fun n => f n i) (g i)) :
    Narrows (fun n => sum s (f n)) (∑ i ∈ s, g i) := by
  simp only [Narrows,sum,Rat.cast_sum]
  exact ⟨tendsto_finsetSum _ (fun i hi => (h i hi).1),tendsto_finsetSum _ (fun i hi => (h i hi).2)⟩

theorem Narrows.pos (hu : Narrows u x) (hx : 0 < x) :
    ∀ᶠ n in atTop, 0 < (u n).l := by
  filter_upwards [hu.1.eventually_const_lt hx] with n hn
  exact_mod_cast hn

theorem Narrows.neg (hu : Narrows u x) (hx : x < 0) :
    ∀ᶠ n in atTop, (u n).r < 0 := by
  filter_upwards [hu.2.eventually_lt_const hx] with n hn
  exact_mod_cast hn

#print axioms Holds.times
#print axioms Narrows.logi
end Box
end MAIS.CoinLine.Cert
