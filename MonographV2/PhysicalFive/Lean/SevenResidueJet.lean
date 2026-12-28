import SevenResidueCenters
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Unscaled derivatives of orders zero through three over the one residue field. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 850000

structure Jet where
  x : K
  d : K
  e : K
  f : K

namespace Jet

def val (a : K) : Jet := ⟨a,0,0,0⟩
def atN (a : Jet) : ℕ → K
  | 0 => a.x
  | 1 => a.d
  | 2 => a.e
  | _ => a.f

def add (a b : Jet) : Jet := ⟨a.x+b.x,a.d+b.d,a.e+b.e,a.f+b.f⟩
def sub (a b : Jet) : Jet := ⟨a.x-b.x,a.d-b.d,a.e-b.e,a.f-b.f⟩
def neg (a : Jet) : Jet := ⟨-a.x,-a.d,-a.e,-a.f⟩
def mul (a b : Jet) : Jet :=
  ⟨a.x*b.x,a.x*b.d+a.d*b.x,
    a.x*b.e+2*a.d*b.d+a.e*b.x,a.x*b.f+3*a.d*b.e+3*a.e*b.d+a.f*b.x⟩

def sum (a : ℕ → Jet) : ℕ → Jet
  | 0 => val 0
  | n+1 => (sum a n).add (a n)

structure Tracks (f : ℝ → ℝ) (a : Jet) : Prop where
  analytic : AnalyticAt ℝ f 0
  red : ∀ n : ℕ, n ≤ 3 → FRed (iteratedDeriv n f 0) (a.atN n)

namespace Tracks
variable {f g : ℝ → ℝ} {a b : Jet}

theorem const {r : ℝ} {s : K} (h : FRed r s) : Tracks (fun _ => r) (val s) := by
  refine ⟨analyticAt_const,?_⟩
  intro n hn
  rw [iteratedDeriv_const]
  interval_cases n <;> first | exact h | exact FRed.of_nat 0

theorem num (n : ℕ) : Tracks (fun _ => (n:ℝ)) (val n) := const (FRed.of_nat n)

theorem time : Tracks (fun t => t) ⟨0,1,0,0⟩ := by
  refine ⟨analyticAt_id,?_⟩
  intro n hn
  rw [iteratedDeriv_fun_id_zero]
  interval_cases n <;> first | exact FRed.of_nat 0 | exact FRed.of_nat 1

theorem diff (h : Tracks f a) (n : ℕ) : ContDiffAt ℝ n f 0 :=
  h.analytic.contDiffAt

theorem add (h : Tracks f a) (k : Tracks g b) :
    Tracks (fun t => f t + g t) (a.add b) := by
  refine ⟨h.analytic.add k.analytic,?_⟩
  intro n hn
  rw [iteratedDeriv_fun_add (h.diff n) (k.diff n)]
  have e := (h.red n hn).add (k.red n hn)
  interval_cases n <;> exact e

theorem sub (h : Tracks f a) (k : Tracks g b) :
    Tracks (fun t => f t - g t) (a.sub b) := by
  refine ⟨h.analytic.sub k.analytic,?_⟩
  intro n hn
  rw [iteratedDeriv_fun_sub (h.diff n) (k.diff n)]
  have e := (h.red n hn).sub (k.red n hn)
  interval_cases n <;> exact e


theorem neg (h : Tracks f a) : Tracks (fun t => -f t) a.neg := by
  refine ⟨h.analytic.neg,?_⟩
  intro n hn
  rw [iteratedDeriv_fun_neg]
  have e := (h.red n hn).neg
  interval_cases n <;> exact e

theorem mul (h : Tracks f a) (k : Tracks g b) :
    Tracks (fun t => f t * g t) (a.mul b) := by
  refine ⟨h.analytic.mul k.analytic,?_⟩
  intro n hn
  rw [iteratedDeriv_fun_mul (h.diff n) (k.diff n)]
  have h₀ := h.red 0 (by decide)
  have k₀ := k.red 0 (by decide)
  have h₁ := h.red 1 (by decide)
  have k₁ := k.red 1 (by decide)
  have h₂ := h.red 2 (by decide)
  have k₂ := k.red 2 (by decide)
  have h₃ := h.red 3 (by decide)
  have k₃ := k.red 3 (by decide)
  rw [iteratedDeriv_zero] at h₀ k₀
  rw [iteratedDeriv_one] at h₁ k₁
  interval_cases n <;> norm_num [Finset.sum_range_succ,Nat.choose]
  · exact h₀.mul k₀
  · exact (h₀.mul k₁).add (h₁.mul k₀)
  · exact ((h₀.mul k₂).add (((FRed.of_nat 2).mul h₁).mul k₁)).add (h₂.mul k₀)
  exact (((h₀.mul k₃).add (((FRed.of_nat 3).mul h₁).mul k₂)).add
    (((FRed.of_nat 3).mul h₂).mul k₁)).add (h₃.mul k₀)

theorem sq (h : Tracks f a) : Tracks (fun t => f t ^ 2) (a.mul a) := by
  simp only [pow_two]
  exact h.mul h

theorem sum (f : ℕ → ℝ → ℝ) (a : ℕ → Jet)
    (h : ∀ i, Tracks (f i) (a i)) (n : ℕ) :
    Tracks (fun t => ∑ i ∈ Finset.range n, f i t) (Jet.sum a n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact num 0
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h n)

#print axioms mul
#print axioms sum
end Tracks
end Jet
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
