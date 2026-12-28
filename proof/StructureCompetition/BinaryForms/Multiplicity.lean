module

public import StructureCompetition.BinaryForms.CubicExclude
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Arbitrary finite lower bounds for the angular orders of zeros. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

open scoped ContDiff
variable {f g : ℝ → ℝ} {t : ℝ} {m n : ℕ}

/-- The first n derivatives, starting with order zero, vanish at t. -/
def Vanishes (f : ℝ → ℝ) (t : ℝ) : ℕ → Prop
  | 0 => True
  | n+1 => f t=0 ∧ Vanishes (deriv f) t n

theorem Vanishes.weaken (h : Vanishes f t n) (hm : m≤n) : Vanishes f t m := by
  induction m generalizing f n with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Vanishes] at h ⊢
      exact ⟨h.1,ih h.2 (by omega)⟩

theorem Vanishes.zero (h : Vanishes f t n) (hn : 0<n) : f t=0 :=
  (show Vanishes f t 1 from h.weaken hn).1

theorem Vanishes.derivative (h : Vanishes f t n) : Vanishes (deriv f) t (n-1) := by
  cases n with
  | zero => trivial
  | succ n => exact h.2

theorem Vanishes.add (h : Vanishes f t n) (k : Vanishes g t n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) : Vanishes (f+g) t n := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨df,cf⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨dg,cg⟩ := contDiff_infty_iff_deriv.mp hg
    have he : deriv (f+g)=deriv f+deriv g := funext fun x => deriv_add (df x) (dg x)
    rw [Vanishes] at h k ⊢
    rw [Pi.add_apply,h.1,k.1,add_zero,he]
    exact ⟨rfl,ih h.2 k.2 cf cg⟩

theorem Vanishes.mul_left (h : Vanishes g t n) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Vanishes (f*g) t n := by
  induction n generalizing f g with
  | zero => trivial
  | succ n ih =>
    obtain ⟨df,cf⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨dg,cg⟩ := contDiff_infty_iff_deriv.mp hg
    have he : deriv (f*g)=deriv f*g+f*deriv g := funext fun x => deriv_mul (df x) (dg x)
    rw [Vanishes,Pi.mul_apply,h.zero (Nat.succ_pos _),mul_zero,he]
    exact ⟨rfl,(ih (h.weaken (Nat.le_succ _)) cf hg).add (ih h.2 hf cg)
      (cf.mul hg) (hf.mul cg)⟩

theorem Vanishes.mul_zero (h : Vanishes g t n) (he : f t=0)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Vanishes (f*g) t (n+1) := by
  induction n generalizing g with
  | zero => exact ⟨by rw [Pi.mul_apply,he,zero_mul],trivial⟩
  | succ n ih =>
    obtain ⟨df,cf⟩ := contDiff_infty_iff_deriv.mp hf
    obtain ⟨dg,cg⟩ := contDiff_infty_iff_deriv.mp hg
    have hh : deriv (f*g)=deriv f*g+f*deriv g := funext fun x => deriv_mul (df x) (dg x)
    rw [Vanishes,Pi.mul_apply,he,zero_mul,hh]
    exact ⟨rfl,(h.mul_left cf hg).add (ih h.2 cg) (cf.mul hg) (hf.mul cg)⟩

end
end StructureCompetition.BinaryForms
