module
public import Mathlib.Tactic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic

/-! The absent pivot in degree e-1 removes both leading rows after one
subtraction, in the original coordinate system and without a translation. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

/-- No term reaches either d-1 or d. In particular the error is zero when d = 0. -/
def Low (d : ℕ) (f : ℝ[X]) := f = 0 ∨ f.natDegree + 2 ≤ d

variable {f g : ℝ[X]} {d b : ℕ}

theorem low_zero (d : ℕ) : Low d 0 := Or.inl rfl

theorem Low.add (hf : Low d f) (hg : Low d g) : Low d (f+g) := by
  rcases hf with rfl|hf
  · simpa using hg
  rcases hg with rfl|hg
  · rw [add_zero];exact Or.inr hf
  exact Or.inr (by have := natDegree_add_le f g; omega)

theorem Low.sub (hf : Low d f) (hg : Low d g) : Low d (f-g) := by
  rw [sub_eq_add_neg]
  refine hf.add ?_
  simpa [Low] using hg

theorem Low.mul (hf : Low d f) (hg : g.natDegree ≤ b) : Low (d+b) (f*g) := by
  rcases hf with rfl|hf
  · exact Or.inl (zero_mul _)
  exact Or.inr (by have := natDegree_mul_le (p:=f) (q:=g); omega)

theorem Low.eq_coeff (hf : Low d f) (i : ℕ) (hi : d ≤ i+1) : f.coeff i = 0 := by
  rcases hf with rfl|hf
  · simp
  exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- A register space with constants, largest pivot e and no pivot e-1,
and two chosen monic elements at its largest pivot. -/
structure Frame where
  e : ℕ
  E : Submodule ℝ ℝ[X]
  P : ℝ[X]
  Q : ℝ[X]
  size : 2 ≤ e
  one : 1 ∈ E
  cap : ∀ f ∈ E, f.natDegree ≤ e
  hole : ∀ f ∈ E, f.natDegree ≠ e-1
  p_mem : P ∈ E
  q_mem : Q ∈ E
  p_top : P.coeff e = 1
  q_top : Q.coeff e = 1

namespace Frame
variable (a : Frame)

def h := 2*a.e
def H := a.P*a.Q

theorem size_h : 2 ≤ a.h := by unfold h; have := a.size; omega
theorem gap : a.e + 2 ≤ a.h := by unfold h; have := a.size; omega

theorem c_mul {u : ℝ[X]} (s : ℝ) (hu : u ∈ a.E) : C s * u ∈ a.E := by
  rw [←smul_eq_C_mul]
  exact a.E.smul_mem s hu

theorem constant (s : ℝ) : C s ∈ a.E := by simpa using a.c_mul s a.one

theorem height : a.H.natDegree ≤ a.h := by
  rw [H,h,two_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (a.cap _ a.p_mem) (a.cap _ a.q_mem))

theorem top : a.H.coeff a.h = 1 := by
  rw [H,h,two_mul,coeff_mul_add_eq_of_natDegree_le (a.cap _ a.p_mem) (a.cap _ a.q_mem),
    a.p_top,a.q_top,one_mul]

theorem lower (hf : f ∈ a.E) (hg : g ∈ a.E) (ht : g.coeff a.e = 1) :
    Low a.e (f-C (f.coeff a.e)*g) := by
  let p := f-C (f.coeff a.e)*g
  have hm : p ∈ a.E := a.E.sub_mem hf (a.c_mul _ hg)
  have cap := a.cap p hm
  have miss := a.hole p hm
  have vanish : p.coeff a.e = 0 := by simp only [p,coeff_sub,coeff_C_mul,ht,mul_one,sub_self]
  by_cases hp : p = 0
  · exact Or.inl hp
  have hne : p.natDegree ≠ a.e := by
    intro he
    rw [←he,coeff_natDegree] at vanish
    exact leadingCoeff_ne_zero.mpr hp vanish
  exact Or.inr (show p.natDegree + 2 ≤ a.e by have := a.size; omega)

theorem pair (hf : f ∈ a.E) (hg : g ∈ a.E) :
    Low a.h (f*g-C (f.coeff a.e*g.coeff a.e)*a.H) := by
  have hf' := (a.lower hf a.p_mem a.p_top).mul (a.cap g hg)
  have hg' := (a.lower hg a.q_mem a.q_top).mul (a.cap _ (a.c_mul (f.coeff a.e) a.p_mem))
  rw [h,two_mul,H,map_mul]
  convert hf'.add hg' using 1
  ring

end Frame
#print axioms Frame.pair
end
end MF25.ChapterSix.RootGeneral
