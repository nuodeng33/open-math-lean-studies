module

public import SignBudget.Model

@[expose] public section

/-!
# Explicit small-budget sign approximants

The orders for budgets 0 to 3 are recorded in the OpenProblemsInNLA
MF-01 small-budget note. The three-product witness here is the odd
septic Hermite interpolant plus (5/128)(x²−1)⁴. That coefficient makes
the seventh-degree term vanish when expanded about x = 1.
-/

set_option autoImplicit false
open Polynomial Set
noncomputable section
namespace SignBudget.Small

variable {δ : ℝ}

theorem linear_fits (h1 : δ ≤ 1) : Fits X δ (1-δ) := by
  refine ⟨sub_nonneg.mpr h1,?_⟩
  intro x hx
  obtain ⟨hl,hu⟩ := hx
  simp only [eval_X,abs_le]
  constructor <;> constructor <;> linarith

theorem upper_zero (_hδ : 0 ≤ δ) (h1 : δ ≤ 1) : E 0 δ ≤ 1-δ :=
  E_le ⟨_,Built.start,Built.start.x_mem⟩ (linear_fits h1)

theorem upper_one (_hδ : 0 ≤ δ) (h1 : δ ≤ 1) : E 1 δ ≤ 1-δ := by
  have hf : Feasible 0 X := ⟨_,Built.start,Built.start.x_mem⟩
  exact E_le hf.weaken (linear_fits h1)

def cubic : Poly := X * (C (3/2) + C (-1/2)*(X*X))

theorem cubic_feasible : Feasible 2 cubic := by
  have h := Built.start
  have h' := h.gate h.x_mem h.x_mem
  have hw := Submodule.add_mem _ (h'.const_mem (3/2))
    (scale (-1/2) (made (degreeLE ℝ 1) X X))
  exact ⟨_,h'.gate h'.x_mem hw,made _ _ _⟩

private theorem bound {x a u : ℝ} (n : ℕ) (hx : x ∈ Icc δ 1)
    (hu : 0 ≤ u) (ha : |a| ≤ u) : |(1-x)^n*a| ≤ u*(1-δ)^n := by
  have hh := sub_nonneg.mpr hx.2
  rw [abs_mul,abs_pow,abs_of_nonneg hh,mul_comm]
  exact mul_le_mul ha (pow_le_pow_left₀ hh (sub_le_sub_left hx.1 _) n)
    (pow_nonneg hh _) hu

theorem cubic_fits (hδ : 0 ≤ δ) (_h1 : δ ≤ 1) : Fits cubic δ (2*(1-δ)^2) := by
  refine ⟨by positivity,?_⟩
  intro x hx
  have he : |(x+2)/2| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2]
  have hp := bound 2 hx (by norm_num : (0:ℝ) ≤ 2) he
  simp only [cubic,eval_mul,eval_add,eval_C,eval_X]
  constructor
  · rw [show x*(3/2 + -1/2 *(x*x))-1 = -((1-x)^2*((x+2)/2)) by ring,abs_neg]
    exact hp
  · convert hp using 2
    ring

theorem upper_two (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : E 2 δ ≤ 2*(1-δ)^2 :=
  E_le cubic_feasible (cubic_fits hδ h1)

def quarticPart (y : Poly) :=
  C (5/128)*y^4 + C (-5/4)*y^2 + C 4*y + C (-15/4)

def octic : Poly := C 1 + (C 1-X)^4 * quarticPart (C 1-X)

theorem octic_feasible : Feasible 3 octic := by
  let y : Poly := C 1-X
  let S := degreeLE ℝ 1
  let V := step S y y
  let W := step V (y^2) (y^2)
  have h : Built 0 S := .start
  have hy : y ∈ S := S.sub_mem (h.const_mem _) h.x_mem
  have hv : Built 1 V := h.gate hy hy
  have h2 : y^2 ∈ V := by rw [sq];exact made _ _ _
  have hw : Built 2 W := hv.gate h2 h2
  have h4 : y^4 ∈ W := by rw [show y^4 = y^2*y^2 by ring];exact made _ _ _
  have ha : quarticPart y ∈ W :=
    W.add_mem (W.add_mem (W.add_mem (scale _ h4) (scale _ (old h2 _ _)))
      (scale _ (old (old hy _ _) _ _))) (hw.const_mem _)
  have hf := hw.gate h4 ha
  exact ⟨_,hf,Submodule.add_mem _ (hf.const_mem _) (made _ _ _)⟩

theorem octic_fits (hδ : 0 ≤ δ) (_h1 : δ ≤ 1) : Fits octic δ (10*(1-δ)^4) := by
  refine ⟨by positivity,?_⟩
  intro x hx
  let y := 1-x
  have hy : 0 ≤ y := sub_nonneg.mpr hx.2
  have hu : y ≤ 1 := by unfold y;linarith [hx.1]
  have hp (j : ℕ) := pow_le_one₀ (n:=j) hy hu
  have hn (j : ℕ) := pow_nonneg hy j
  have ha : |(5/128)*y^4 + (-5/4)*y^2 + 4*y + (-15/4)| ≤ 10 := by
    rw [abs_le];constructor <;> linarith [hp 4,hp 2,hn 4,hn 2]
  have hb : |(5/128)*y^4 - (5/8)*y^3 + (25/8)*y^2 - (13/2)*y + 5| ≤ 10 := by
    rw [abs_le];constructor <;> linarith [hp 4,hp 3,hp 2,hn 4,hn 3,hn 2]
  simp only [octic,quarticPart,eval_add,eval_sub,eval_C,eval_mul,eval_X,eval_pow]
  constructor
  · convert bound 4 hx (by norm_num : (0:ℝ) ≤ 10) ha using 2
    unfold y
    ring
  · convert bound 4 hx (by norm_num : (0:ℝ) ≤ 10) hb using 2
    unfold y
    ring

theorem upper_three (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : E 3 δ ≤ 10*(1-δ)^4 :=
  E_le octic_feasible (octic_fits hδ h1)

end SignBudget.Small
