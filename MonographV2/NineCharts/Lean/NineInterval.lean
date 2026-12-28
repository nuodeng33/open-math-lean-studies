module

public import Mathlib.Tactic

/- The dyadic estimates of MatrixCertificates.Interval specialized to 512 fractional bits. -/
@[expose] public section

/-! Outward-rounded dyadic intervals with an exact two-point secant semantics.
All endpoint computations use integers with a fixed denominator. -/
namespace MultiplicationBudget.Nine.Dyadic

set_option exponentiation.threshold 1024

def scale : ℤ := 2^512

structure I where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

namespace I

def point (u : ℤ) : I := ⟨u,u⟩
instance : Zero I := ⟨point 0⟩
instance : One I := ⟨point scale⟩
instance : Add I := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg I := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
def rawLo (a b : I) : ℤ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
def rawHi (a b : I) : ℤ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
instance : Mul I := ⟨fun a b => ⟨rawLo a b / scale, -((-rawHi a b) / scale)⟩⟩
def bound (a : I) := max |a.lo| |a.hi|
def Mem (a : I) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ (scale : ℝ)*x ∧ (scale : ℝ)*x ≤ (a.hi : ℝ)

theorem scale_pos : 0 < (scale : ℝ) := by norm_num [scale]
theorem mem_zero : (0 : I).Mem 0 := by
  change ((0:ℤ):ℝ) ≤ (scale:ℝ)*0 ∧ (scale:ℝ)*0 ≤ ((0:ℤ):ℝ)
  simp
theorem mem_one : (1 : I).Mem 1 := by change (scale:ℝ) ≤ _ ∧ _ ≤ (scale:ℝ); simp
theorem mem_point (u : ℤ) : (point u).Mem ((u:ℝ) / (scale:ℝ)) := by
  change (u:ℝ) ≤ _ ∧ _ ≤ (u:ℝ)
  rw [mul_div_cancel₀ _ scale_pos.ne']
  simp

theorem Mem.add {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a+b).Mem (x+y) := by
  change ((a.lo+b.lo:ℤ):ℝ) ≤ _ ∧ _ ≤ ((a.hi+b.hi:ℤ):ℝ)
  push_cast
  rw [mul_add]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

theorem Mem.neg {a : I} {x : ℝ} (hx : a.Mem x) : (-a).Mem (-x) := by
  change ((-a.hi:ℤ):ℝ) ≤ _ ∧ _ ≤ ((-a.lo:ℤ):ℝ)
  push_cast; rw [mul_neg]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem corner_lower {a b c d x y L : ℝ}
    (hax:a≤x) (hxb:x≤b) (hcy:c≤y) (hyd:y≤d)
    (h1:L≤a*c) (h2:L≤a*d) (h3:L≤b*c) (h4:L≤b*d) : L≤x*y := by
  by_cases hy : 0 ≤ y
  · apply le_trans _ (mul_le_mul_of_nonneg_right hax hy)
    by_cases ha : 0 ≤ a
    · exact h1.trans (mul_le_mul_of_nonneg_left hcy ha)
    · exact h2.trans (mul_le_mul_of_nonpos_left hyd (le_of_not_ge ha))
  · apply le_trans _ (mul_le_mul_of_nonpos_right hxb (le_of_not_ge hy))
    by_cases hb : 0 ≤ b
    · exact h3.trans (mul_le_mul_of_nonneg_left hcy hb)
    · exact h4.trans (mul_le_mul_of_nonpos_left hyd (le_of_not_ge hb))

private theorem corner_upper {a b c d x y U : ℝ}
    (hax:a≤x) (hxb:x≤b) (hcy:c≤y) (hyd:y≤d)
    (h1:a*c≤U) (h2:a*d≤U) (h3:b*c≤U) (h4:b*d≤U) : x*y≤U := by
  have nh := corner_lower (neg_le_neg hxb) (neg_le_neg hax) hcy hyd
    (show -U≤(-b)*c by linarith) (show -U≤(-b)*d by linarith)
    (show -U≤(-a)*c by linarith) (show -U≤(-a)*d by linarith)
  linarith

theorem Mem.mul {a b : I} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (a*b).Mem (x*y) := by
  have hL : (rawLo a b : ℝ) ≤ ((scale:ℝ)*x)*((scale:ℝ)*y) := by
    apply corner_lower hx.1 hx.2 hy.1 hy.2
    all_goals exact_mod_cast (by unfold rawLo; omega : _)
  have hU : ((scale:ℝ)*x)*((scale:ℝ)*y) ≤ (rawHi a b : ℝ) := by
    apply corner_upper hx.1 hx.2 hy.1 hy.2
    all_goals exact_mod_cast (by unfold rawHi; omega : _)
  have hn : scale ≠ 0 := by decide +kernel
  have hf : ((rawLo a b / scale : ℤ):ℝ)*(scale:ℝ) ≤ (rawLo a b:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (rawLo a b) hn
  have hg : (((-rawHi a b) / scale : ℤ):ℝ)*(scale:ℝ) ≤ -(rawHi a b:ℝ) := by
    exact_mod_cast Int.ediv_mul_le (-rawHi a b) hn
  constructor
  · change ((rawLo a b / scale : ℤ):ℝ) ≤ (scale:ℝ)*(x*y)
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    nlinarith only [hf,hL]
  · change (scale:ℝ)*(x*y) ≤ ((-((-rawHi a b)/scale) : ℤ):ℝ)
    push_cast
    apply (mul_le_mul_iff_left₀ scale_pos).mp
    nlinarith only [hg,hU]

theorem Mem.abs_le {a : I} {x : ℝ} (hx : a.Mem x) :
    |x| ≤ (a.bound:ℝ)/(scale:ℝ) := by
  apply (le_div_iff₀ scale_pos).mpr
  have hl : (-(a.bound:ℝ)) ≤ (a.lo:ℝ) := by
    exact_mod_cast (show -a.bound ≤ a.lo by unfold bound; have := neg_abs_le a.lo; omega)
  have hr : (a.hi:ℝ) ≤ (a.bound:ℝ) := by
    exact_mod_cast (le_max_of_le_right (le_abs_self a.hi) : a.hi ≤ a.bound)
  have h := _root_.abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hr⟩
  rwa [abs_mul,abs_of_pos scale_pos,mul_comm] at h

end I

structure Jet (n : ℕ) where
  val : I
  slope : Fin n → I

namespace Jet
variable {n : ℕ}
instance : Zero (Jet n) := ⟨⟨0,fun _=>0⟩⟩
instance : One (Jet n) := ⟨⟨1,fun _=>0⟩⟩
instance : Add (Jet n) := ⟨fun a b=>⟨a.val+b.val, fun j=>a.slope j + b.slope j⟩⟩
instance : Neg (Jet n) := ⟨fun a=>⟨-a.val,fun j=> -(a.slope j)⟩⟩
instance : Mul (Jet n) := ⟨fun a b=>⟨a.val*b.val, fun j=>a.slope j*b.val + a.val*b.slope j⟩⟩
end Jet

structure Covers {n : ℕ} (X : Set (Fin n → ℝ)) (a : Jet n) (f : (Fin n → ℝ) → ℝ) : Prop where
  value : ∀ x ∈ X, a.val.Mem (f x)
  secant : ∀ x ∈ X, ∀ y ∈ X, ∃ s : Fin n → ℝ,
    (∀ j, (a.slope j).Mem (s j)) ∧ f x - f y = ∑ j, s j*(x j-y j)

namespace Covers
variable {n : ℕ} {X : Set (Fin n → ℝ)} {a b : Jet n} {f g : (Fin n → ℝ) → ℝ}

theorem const {v : ℝ} {i : I} (h : i.Mem v) : Covers X (⟨i,fun _=>0⟩ : Jet n) (fun _=>v) := by
  refine ⟨fun _ _=>h, fun x _ y _=>⟨fun _=>0,fun _=>I.mem_zero,?_⟩⟩
  simp

theorem zero : Covers X (0:Jet n) (fun _=>0) := const I.mem_zero
theorem one : Covers X (1:Jet n) (fun _=>1) := const I.mem_one

theorem param (j : Fin n) {i : I} (h : ∀ x ∈ X, i.Mem (x j)) :
    Covers X (⟨i,fun k=>if k=j then 1 else 0⟩ : Jet n) (fun x=>x j) := by
  refine ⟨h,fun x _ y _=>⟨fun k=>if k=j then 1 else 0,?_,?_⟩⟩
  · intro k
    by_cases e : k=j
    · simpa only [e,ite_true] using I.mem_one
    · simpa only [e,ite_false] using I.mem_zero
  · simp [ite_mul]

theorem add (ha : Covers X a f) (hb : Covers X b g) :
    Covers X (a+b) (fun x=>f x+g x) := by
  refine ⟨fun x hx=>(ha.value x hx).add (hb.value x hx),?_⟩
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := ha.secant x hx y hy
  obtain ⟨v,hv,ev⟩ := hb.secant x hx y hy
  refine ⟨fun j=>u j+v j,fun j=>(hu j).add (hv j),?_⟩
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

theorem neg (ha : Covers X a f) : Covers X (-a) (fun x=> -(f x)) := by
  refine ⟨fun x hx=>(ha.value x hx).neg,?_⟩
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := ha.secant x hx y hy
  refine ⟨fun j=> -u j,fun j=>(hu j).neg,?_⟩
  simp only [neg_mul, Finset.sum_neg_distrib, ← eu]
  ring

theorem mul (ha : Covers X a f) (hb : Covers X b g) :
    Covers X (a*b) (fun x=>f x*g x) := by
  refine ⟨fun x hx=>(ha.value x hx).mul (hb.value x hx),?_⟩
  intro x hx y hy
  obtain ⟨u,hu,eu⟩ := ha.secant x hx y hy
  obtain ⟨v,hv,ev⟩ := hb.secant x hx y hy
  refine ⟨fun j=>u j*g x+f y*v j,fun j=>((hu j).mul (hb.value x hx)).add ((ha.value y hy).mul (hv j)),?_⟩
  calc
    _ = g x*(f x-f y) + f y*(g x-g y) := by ring
    _ = _ := by
      rw [eu,ev,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun _ _=>by ring)

end Covers
end MultiplicationBudget.Nine.Dyadic
