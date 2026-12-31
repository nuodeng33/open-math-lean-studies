import TriangleMain

namespace TriangleReturn
open Finset CubicReturn

variable {I : Type*} [Fintype I] [DecidableEq I] {c u : I → ℝ} {d : I → I → ℝ}
  {E : Cube I} {a r : ℝ}

theorem forceValue (hc : ∀ i, |c i| ≤ |a|)
    (hcost : energy (column (adjoin a c) (resid r u d E)) ≤ 4)
    (hy : graph (column (adjoin a c) (resid r u d E)) none=0)
    (hz : graph (column (adjoin a c) (resid r u d E)) (some none)=0) :
    a= -1 := by
  obtain ⟨b,U,D,W,h⟩ := named c u d E
  have hs : ∀ i, -|a| ≤ adjoin a c i := by
    intro i
    cases i with
    | none => exact neg_le.mp (neg_le_abs a)
    | some i => exact (abs_le.mp (hc i)).1
  have hsmall : b < |a| := by
    by_contra! he
    have hl : 2*|a|^2 ≤ vMass (adjoin a c) := by
      rw [normAdjoin,h.cb,sq_abs]
      nlinarith [sq_abs a, abs_nonneg a]
    exact (heavy (abs_nonneg _) hs hcost hl).ne' hy
  have hneg : a < 0 := by
    by_contra! ha
    rw [abs_of_nonneg ha] at hsmall
    exact (positiveHead ha hsmall.le (fun i => (abs_le.mp (h.bound i)).1) h.cb hcost).ne' hy
  rw [abs_of_neg hneg] at hsmall
  have hlim : -a ≤ 1 := by
    have hh := hcost
    rw [normColumn,normAdjoin,h.cb] at hh
    nlinarith [e_nn (resid r u d E),sq_nonneg b]
  have hge : 1 ≤ -a := by
    by_contra! he
    have hpos := h.negativeHead (a:= -a) (by linarith) hsmall.le he
      (by simpa only [neg_neg] using hcost) (r:=r)
      (by simpa only [neg_neg] using hz)
    rw [neg_neg,hy] at hpos
    exact hpos.false
  linarith

omit [DecidableEq I] in
theorem zeroArray {x : I → ℝ} (h : vMass x = 0) : x=0 := by
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i (mem_univ i)
  exact sq_eq_zero_iff.mp hi

omit [DecidableEq I] in
theorem zeroPlane {x : I → I → ℝ} (h : mass x = 0) : x=0 := by
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => v_nn (x j))).mp h i (mem_univ i)
  exact zeroArray hi

omit [DecidableEq I] in
theorem zeroCube {x : Cube I} (h : energy x = 0) : x=0 := by
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => mass_nn (x j))).mp h i (mem_univ i)
  exact zeroPlane hi

def triangle (I : Type*) [DecidableEq I] : Cube (Option (Option I)) :=
  column (adjoin (-1) 0) 0

theorem shape (hc : ∀ i, |c i| ≤ |a|)
    (hcost : energy (column (adjoin a c) (resid r u d E)) ≤ 4)
    (hy : graph (column (adjoin a c) (resid r u d E)) none=0)
    (hz : graph (column (adjoin a c) (resid r u d E)) (some none)=0) :
    column (adjoin a c) (resid r u d E)=triangle I := by
  have ha := forceValue hc hcost hy hz
  rw [normColumn,normAdjoin,normResid,ha] at hcost
  have hb : vMass c = 0 ∧ r = 0 ∧ vMass u = 0 ∧ mass d = 0 ∧ energy E = 0 := by
    have h₁ := v_nn c
    have h₂ := v_nn u
    have h₃ := mass_nn d
    have h₄ := e_nn E
    refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg r]
  obtain ⟨hc0,hr,hu,hd,hE⟩ := hb
  have he : resid r u d E=0 := zeroCube (by
    rw [normResid,hr,hu,hd,hE]
    norm_num)
  rw [he,ha,zeroArray hc0]
  rfl

end TriangleReturn
