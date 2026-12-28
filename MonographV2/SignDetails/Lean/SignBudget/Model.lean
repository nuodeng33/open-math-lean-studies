module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

abbrev Poly := ℝ[X]
abbrev Pool := Submodule ℝ Poly

/-- The span after one possibly redundant product. -/
def step (S : Pool) (f g : Poly) : Pool := S ⊔ Submodule.span ℝ {f * g}

/-- A straight-line program. Each charged line multiplies two elements
of the existing real span. Padding with zero products is allowed. -/
inductive Built : ℕ → Pool → Prop where
  | start : Built 0 (degreeLE ℝ 1)
  | gate {m : ℕ} {S : Pool} {f g : Poly} :
      Built m S → f ∈ S → g ∈ S → Built (m+1) (step S f g)

def Feasible (m : ℕ) (p : Poly) : Prop := ∃ S, Built m S ∧ p ∈ S

/-- A uniform upper bound on both intervals, parametrized by |x|. -/
def Fits (p : Poly) (δ ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ x ∈ Icc δ 1, |p.eval x - 1| ≤ ε ∧ |p.eval (-x) + 1| ≤ ε

/-- The output stays in a pair of intervals, with the sign preserved. -/
def Moves (p : Poly) (δ σ : ℝ) : Prop :=
  ∀ x ∈ Icc δ 1, p.eval x ∈ Icc σ 1 ∧ -p.eval (-x) ∈ Icc σ 1

/-- Infimum of all certified uniform error bounds. -/
def errors (m : ℕ) (δ : ℝ) : Set ℝ := {ε | ∃ p, Feasible m p ∧ Fits p δ ε}

def E (m : ℕ) (δ : ℝ) := sInf (errors m δ)

variable {m : ℕ} {S : Pool} {p f g : Poly} {δ ε : ℝ}

theorem mem_step : p ∈ step S f g ↔ ∃ a : ℝ, ∃ r ∈ S, p = C a * (f * g) + r := by
  constructor
  · intro hp
    obtain ⟨r,hr,w,hw,he⟩ := Submodule.mem_sup.mp hp
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨a,r,hr,by rw [← he, smul_eq_C_mul, add_comm]⟩
  · rintro ⟨a,r,hr,rfl⟩
    exact Submodule.mem_sup.mpr ⟨r,hr,_,Submodule.mem_span_singleton.mpr
      ⟨a,smul_eq_C_mul a⟩,add_comm _ _⟩

theorem old (hp : p ∈ S) (f g : Poly) : p ∈ step S f g :=
  (show S ≤ step S f g from le_sup_left) hp

theorem made (S : Pool) (f g : Poly) : f * g ∈ step S f g :=
  mem_step.mpr ⟨1,0,S.zero_mem,by simp⟩

theorem scale (a : ℝ) (hp : p ∈ S) : C a * p ∈ S := by
  rw [← smul_eq_C_mul]
  exact S.smul_mem a hp

theorem Built.base (hs : Built m S) : degreeLE ℝ 1 ≤ S := by
  induction hs with
  | start => exact le_rfl
  | gate _ _ _ ih => exact le_trans ih le_sup_left

theorem Built.const_mem (hs : Built m S) (a : ℝ) : C a ∈ S :=
  hs.base (mem_degreeLE.mpr (by compute_degree!))

theorem Built.x_mem (hs : Built m S) : X ∈ S :=
  hs.base (mem_degreeLE.mpr (by simp))

theorem Built.bound (hs : Built m S) {p : Poly} (hp : p ∈ S) : p.natDegree ≤ 2^m := by
  induction hs generalizing p with
  | start => simpa using (natDegree_le_of_degree_le (n := 1) (mem_degreeLE.mp hp))
  | @gate m S f g _ hf hg ih =>
    obtain ⟨a,r,hr,rfl⟩ := mem_step.mp hp
    apply natDegree_add_le _ _ |>.trans
    refine max_le ((natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)) ?_
    · rw [pow_succ, mul_two]
      exact Nat.add_le_add (ih hf) (ih hg)
    · rw [pow_succ, mul_two]
      exact (ih hr).trans (Nat.le_add_right ..)

theorem Feasible.bound (hp : Feasible m p) : p.natDegree ≤ 2^m := by
  obtain ⟨S,hS,h⟩ := hp
  exact hS.bound h

theorem Feasible.weaken (hp : Feasible m p) : Feasible (m+1) p := by
  obtain ⟨S,hS,h⟩ := hp
  exact ⟨_, hS.gate S.zero_mem S.zero_mem, old h 0 0⟩

theorem feasible_zero (m : ℕ) : Feasible m 0 := by
  induction m with
  | zero => exact ⟨_,.start,Submodule.zero_mem _⟩
  | succ _ ih => exact ih.weaken

theorem errors_nonempty (m : ℕ) (δ : ℝ) : (errors m δ).Nonempty :=
  ⟨1,0,feasible_zero m,by simp [Fits]⟩

theorem E_le (hp : Feasible m p) (he : Fits p δ ε) : E m δ ≤ ε :=
  csInf_le (show BddBelow (errors m δ) from ⟨0,by rintro _ ⟨_,_,h⟩; exact h.1⟩)
    ⟨p,hp,he⟩

theorem le_E {ε₀ : ℝ} (h : ∀ p, Feasible m p → ∀ ε, Fits p δ ε → ε₀ ≤ ε) : ε₀ ≤ E m δ := by
  apply le_csInf (errors_nonempty m δ)
  rintro ε ⟨p,hp,he⟩
  exact h p hp ε he

end SignBudget
