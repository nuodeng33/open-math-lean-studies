module

public import ARealIndexLocal.Linearization
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section

namespace MultiplicationBudget.ARealIndexLocal
open Filter Topology
noncomputable section

def lin2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ+b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ+d • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem lin2_apply (a b c d : ℝ) (p : ℝ × ℝ) :
    lin2 a b c d p=(a*p.1+b*p.2,c*p.1+d*p.2) := rfl

def det2 (a b c d : ℝ) : ℝ := a*d-b*c

def inv2 (a b c d : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  lin2 (d/det2 a b c d) (-b/det2 a b c d) (-c/det2 a b c d) (a/det2 a b c d)

theorem inv2_left (a b c d : ℝ) (h : det2 a b c d ≠ 0) (p : ℝ × ℝ) :
    inv2 a b c d (lin2 a b c d p)=p := by
  rw [inv2,lin2_apply,lin2_apply]
  apply Prod.ext <;> dsimp only
  all_goals field_simp
  all_goals unfold det2
  all_goals ring

theorem matrix_fderiv (f g : ℝ → ℝ → ℝ) (u l : ℝ)
    (h : DifferentiableAt ℝ (fun p : ℝ × ℝ => (f p.1 p.2,g p.1 p.2)) (u,l)) :
    HasFDerivAt (fun p : ℝ × ℝ => (f p.1 p.2,g p.1 p.2))
      (lin2 (deriv (fun x => f x l) u) (deriv (f u) l)
        (deriv (fun x => g x l) u) (deriv (g u) l)) (u,l) := by
  let L := fderiv ℝ (fun p : ℝ × ℝ => (f p.1 p.2,g p.1 p.2)) (u,l)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => (f p.1 p.2,g p.1 p.2)) L (u,l) := h.hasFDerivAt
  have Hx := hL.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u l))
  have Hy := hL.comp_hasDerivAt l ((hasDerivAt_const l u).prodMk (hasDerivAt_id l))
  have h1 : deriv (fun x => f x l) u=(L (1,0)).1  := by
    have H := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u Hx
    simpa [Function.comp_def] using H.deriv
  have h2 : deriv (f u) l=(L (0,1)).1 := by
    have H := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt l Hy
    simpa [Function.comp_def] using H.deriv
  have h3 : deriv (fun x => g x l) u=(L (1,0)).2 := by
    have H := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt u Hx
    simpa [Function.comp_def] using H.deriv
  have h4 : deriv (g u) l=(L (0,1)).2 := by
    have H := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt l Hy
    simpa [Function.comp_def] using H.deriv
  have he : L=lin2 (deriv (fun x => f x l) u) (deriv (f u) l)
        (deriv (fun x => g x l) u) (deriv (g u) l) := by
    apply ContinuousLinearMap.ext
    intro p
    rw [lin2_apply,h1,h2,h3,h4]
    have H : p = p.1 • ((1,0) : ℝ × ℝ)+p.2 • ((0,1) : ℝ × ℝ) := by ext <;> simp
    calc
      L p = L (p.1 • ((1,0) : ℝ × ℝ)+p.2 • ((0,1) : ℝ × ℝ)) := congrArg L H
      _ = _ := by rw [map_add,map_smul,map_smul]; ext <;> simp [mul_comm]
  rw [←he]
  exact hL

end
end MultiplicationBudget.ARealIndexLocal
