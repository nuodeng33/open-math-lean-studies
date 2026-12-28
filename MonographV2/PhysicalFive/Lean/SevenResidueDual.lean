import SevenResiduePositions
import Mathlib.FieldTheory.Finite.Basic

/-! Exact first-order transfer for arm formulas, including the derivative
at the zero mark. Products and quotients use the actual real chain rule. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 6200

def rev (a : K) : K := a^419

theorem rev_eq {a : K} (h : a ≠ 0) : rev a = a⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  exact (pow_succ a 419).symm.trans (ZMod.pow_card_sub_one_eq_one h)

structure Dual where
  base : K
  tangent : K

namespace Dual
def val (a : K) : Dual := ⟨a,0⟩
def point (a : K) : Dual := ⟨a,1⟩
def add (a b : Dual) : Dual := ⟨a.base+b.base,a.tangent+b.tangent⟩
def sub (a b : Dual) : Dual := ⟨a.base-b.base,a.tangent-b.tangent⟩
def neg (a : Dual) : Dual := ⟨-a.base,-a.tangent⟩
def mul (a b : Dual) : Dual := ⟨a.base*b.base,a.tangent*b.base+a.base*b.tangent⟩
def div (a b : Dual) : Dual :=
  ⟨a.base*rev b.base,(a.tangent*b.base-a.base*b.tangent)*rev (b.base^2)⟩

structure At (u : ℝ) (f : ℝ → ℝ) (v : Dual) : Prop where
  base : FRed (f u) v.base
  derivative : ∃ d, HasDerivAt f d u ∧ FRed d v.tangent

namespace At
variable {u : ℝ} {f g : ℝ → ℝ} {a b : Dual}

theorem const {x : ℝ} {c : K} (h : FRed x c) : At u (fun _ => x) (val c) :=
  ⟨h,0,hasDerivAt_const _ _,FRed.of_nat 0⟩

theorem num (n : ℕ) : At u (fun _ => (n:ℝ)) (val n) := const (FRed.of_nat n)

theorem point {c : K} (h : FRed u c) : At u (fun t => t) (Dual.point c) :=
  ⟨h,1,hasDerivAt_id' _,FRed.of_nat 1⟩

theorem add (h : At u f a) (k : At u g b) : At u (fun t => f t + g t) (a.add b) := by
  obtain ⟨d,hd,rd⟩ := h.derivative
  obtain ⟨e,he,re⟩ := k.derivative
  exact ⟨h.base.add k.base,_,hd.add he,rd.add re⟩

theorem sub (h : At u f a) (k : At u g b) : At u (fun t => f t - g t) (a.sub b) := by
  obtain ⟨d,hd,rd⟩ := h.derivative
  obtain ⟨e,he,re⟩ := k.derivative
  exact ⟨h.base.sub k.base,_,hd.sub he,rd.sub re⟩

theorem neg (h : At u f a) : At u (fun t => -f t) a.neg := by
  obtain ⟨d,hd,rd⟩ := h.derivative
  exact ⟨h.base.neg,_,hd.neg,rd.neg⟩

theorem mul (h : At u f a) (k : At u g b) : At u (fun t => f t * g t) (a.mul b) := by
  obtain ⟨d,hd,rd⟩ := h.derivative
  obtain ⟨e,he,re⟩ := k.derivative
  exact ⟨h.base.mul k.base,_,hd.mul he,(rd.mul k.base).add (h.base.mul re)⟩

theorem sq (h : At u f a) : At u (fun t => f t ^ 2) (a.mul a) := by
  simp only [pow_two]
  exact h.mul h

theorem div (h : At u f a) (k : At u g b) (hb : b.base ≠ 0) :
    At u (fun t => f t / g t) (a.div b) := by
  obtain ⟨d,hd,rd⟩ := h.derivative
  obtain ⟨e,he,re⟩ := k.derivative
  unfold Dual.div
  rw [rev_eq hb,rev_eq (pow_ne_zero 2 hb),← div_eq_mul_inv,← div_eq_mul_inv]
  exact ⟨h.base.div k.base hb,_,hd.div he (k.base.nonzero hb),
    ((rd.mul k.base).sub (h.base.mul re)).div (k.base.pow 2) (pow_ne_zero 2 hb)⟩

theorem tangent (h : At u f a) : FRed (deriv f u) a.tangent := by
  obtain ⟨d,hd,rd⟩ := h.derivative
  rw [hd.deriv]
  exact rd

#print axioms div
#print axioms tangent
end At
end Dual
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
