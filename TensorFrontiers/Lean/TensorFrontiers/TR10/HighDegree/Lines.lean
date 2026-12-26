module

public import TensorFrontiers.TR10.HighDegree.Anchor

/-! Polynomial dependence along lines and unique continuation on the configuration space. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

open Polynomial

def polyAlong (f : Config d n → ℂ) : Prop :=
  ∀ x y, ∃ p : ℂ[X], ∀ t : ℂ, f (x + t • y) = p.eval t

theorem polyAlong.mul {f g : Config d n → ℂ} (hf : polyAlong f) (hg : polyAlong g) :
    polyAlong fun w => f w * g w := by
  intro x y
  obtain ⟨p, hp⟩ := hf x y
  obtain ⟨q, hq⟩ := hg x y
  exact ⟨p*q, fun t => by dsimp only; rw [hp, hq, Polynomial.eval_mul]⟩

theorem polyAlong.constant (c : ℂ) : polyAlong (fun _ : Config d n => c) :=
  fun _ _ => ⟨C c, fun _ => (Polynomial.eval_C).symm⟩

theorem polyAlong.sum {ι : Type} [Fintype ι] (f : ι → Config d n → ℂ)
    (h : ∀ j, polyAlong (f j)) :
    polyAlong fun w => ∑ j, f j w := by
  intro x y
  choose p hp using fun j => h j x y
  refine ⟨∑ j, p j, fun t => ?_⟩
  rw [Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => hp j t

theorem polyAlong.prod {ι : Type} [Fintype ι] (f : ι → Config d n → ℂ)
    (h : ∀ j, polyAlong (f j)) :
    polyAlong fun w => ∏ j, f j w := by
  intro x y
  choose p hp using fun j => h j x y
  refine ⟨∏ j, p j, fun t => ?_⟩
  change _ = Polynomial.evalRingHom t (∏ j, p j)
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => hp j t

theorem polyAlong.eval (T : Tensor d n) : polyAlong (ev T) := by
  apply polyAlong.sum (fun w x => T w * weight x w)
  intro w
  apply (polyAlong.constant _).mul
  apply polyAlong.prod (fun i x => x i (w i))
  intro i x y
  refine ⟨C (x i (w i)) + X * C (y i (w i)), ?_⟩
  intro t
  simp [smul_eq_mul]
  exact mul_comm _ _

theorem polyAlong.update {f : Config d n → ℂ} (hf : polyAlong f)
    (i : Fin d) (u : Space n) :
    polyAlong fun y => f (Function.update y i u) := by
  intro x y
  obtain ⟨p, hp⟩ := hf (Function.update x i u) (Function.update y i 0)
  refine ⟨p, ?_⟩
  intro t
  rw [← hp]
  apply congrArg f
  funext j
  by_cases hj : j = i
  · simp [hj]
  simp [hj]

theorem polyAlong.extend {f g : Config d n → ℂ} {x : Config d n}
    (hf : polyAlong f) (hg : polyAlong g)
    (h : ∀ᶠ z in 𝓝 x, f z = g z) (w : Config d n) : f w = g w := by
  obtain ⟨p, hp⟩ := hf x (w-x)
  obtain ⟨q, hq⟩ := hg x (w-x)
  have he : p = q := by
    by_contra hn
    have hfin := Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr hn)
    have ht : Tendsto (fun t : ℂ => x + t • (w-x)) (𝓝[≠] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℂ => x + t • (w-x)) := by fun_prop
      simpa using (hc.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto
    obtain ⟨t, ht, hne⟩ := ((ht.eventually h).and (punctured hfin 0)).exists
    apply hne
    show (p-q).eval t = 0
    rw [Polynomial.eval_sub, ← hp, ← hq, ht, sub_self]
  have ht := (hp 1).trans ((congrArg (Polynomial.eval 1) he).trans (hq 1).symm)
  simpa using ht

theorem polyAlong.generic_ne {f : Config d n → ℂ} (hf : polyAlong f) (hc : Continuous f)
    (hn : ∃ w, f w ≠ 0) : Generic fun y => f y ≠ 0 := by
  apply generic_open (fun x hx => (hc.tendsto x).eventually_ne hx)
  intro x he
  obtain ⟨w, hw⟩ := hn
  exact hw (hf.extend (polyAlong.constant 0) (he.mono fun _ h => not_not.mp h) w)

end TensorFrontiers.TR10.HighDegree
