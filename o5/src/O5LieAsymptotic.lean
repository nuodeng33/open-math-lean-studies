module

public import O5LieTerminal
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-! A first nonzero finite jet yields a right-hand leading coefficient,
without a power series solution theorem. -/
open Filter Set
open scoped Topology
namespace MAIS.O5Lie

theorem finite_jet_leading_coefficient (n : ℕ) (f : ℕ → ℝ → ℝ)
    (hc : ∀ j, Tendsto (f j) (𝓝[>] (0:ℝ)) (𝓝 (f j 0)))
    (hd : ∀ j, ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt (f j) (f (j+1) x) x)
    (hzero : ∀ j < n, f j 0 = 0) :
    Tendsto (fun x : ℝ => f 0 x / x^n) (𝓝[>] 0) (𝓝 (f n 0 / (n.factorial:ℝ))) := by
  induction n generalizing f with
  | zero =>
    simpa using hc 0
  | succ n ih =>
    let F := fun j => f (j+1)
    have h (j : ℕ) (hj : j < n) : F j 0 = 0 := hzero (j+1) (by omega)
    have hIH := ih F (fun j => hc (j+1)) (fun j => hd (j+1)) h
    have hfa : Tendsto (f 0) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [hzero 0 (Nat.succ_pos n)] using hc 0
    have hga : Tendsto (fun t : ℝ => t^(n+1)) (𝓝[>] 0) (𝓝 0) := by
      have hp : Continuous (fun t : ℝ => t^(n+1)) := by fun_prop
      have hT := (hp.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0)
      change Tendsto (fun t : ℝ => t^(n+1)) (𝓝[>] 0) (𝓝 ((0:ℝ)^(n+1))) at hT
      simpa only [pow_succ,mul_zero] using hT
    have hgd : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), HasDerivAt
        (fun t => t^(n+1)) (↑(n+1) * t^n) t := by
      refine Eventually.of_forall fun t => ?_
      simpa using hasDerivAt_pow (n+1) t
    have hNon : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), (↑(n+1):ℝ)*t^n ≠ 0 := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with t ht
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) (pow_ne_zero _ (ne_of_gt ht))
    have hlim : Tendsto (fun t : ℝ => f 1 t / (↑(n+1) * t^n)) (𝓝[>] 0)
        (𝓝 (f (n+1) 0 / ((n+1).factorial:ℝ))) := by
      have hfun : (fun t : ℝ => f 1 t / (↑(n+1) * t^n)) =
          fun t => (F 0 t / t^n) / (↑(n+1):ℝ) := by
        funext t
        simp [F,div_div,mul_comm]
      rw [hfun]
      convert hIH.div_const (↑(n+1):ℝ) using 1
      simp only [F,Nat.factorial_succ,Nat.cast_mul,div_div,mul_comm]
    exact HasDerivAt.lhopital_zero_nhdsGT (hd 0) hgd hNon hfa hga hlim

end MAIS.O5Lie
#print axioms MAIS.O5Lie.finite_jet_leading_coefficient
