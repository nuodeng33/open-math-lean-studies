module

public import AQuadric.GradientRows
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Convert

/-! A-QUADRIC-INFINITY. The potential along every differentiable arc, over any normed field of characteristic zero. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (d : Input 𝕜)
  {u w l g : 𝕜 → 𝕜} {U W L G t : 𝕜}

set_option maxHeartbeats 600000 in
theorem potential_path (hu : HasDerivAt u U t) (hw : HasDerivAt w W t)
    (hl : HasDerivAt l L t) :
    HasDerivAt (fun s => d.potential (u s) (w s) (l s))
      (d.du (u t) (w t) (l t)*U + d.dw (u t) (w t) (l t)*W +
        d.dl (u t) (w t) (l t)*L) t := by
  have h₄ := (((hl.pow 3).mul ((hw.const_mul d.p).add (hu.const_mul d.q))).sub
    (((hl.pow 4).const_mul (d.p*d.q)).div_const 2)).sub
    ((((hl.pow 2).const_mul 2).mul hu).mul hw)
  have h₃ := (((((((hu.pow 3).const_mul d.axis).div_const 3).add
    (((hw.pow 3).const_mul d.κ).div_const 3)).add
    (((hu.pow 2).const_mul d.mixed).mul hw)).add
    ((hl.const_mul (d.κ*d.T)).mul (hu.pow 2))).add
    (((hl.const_mul d.cULW).mul hu).mul hw)).add
    (((hl.pow 2).const_mul d.cULL).mul hu)
  have h₃' := (h₃.add (((hl.pow 2).const_mul d.cWLL).mul hw)).add
    (((hl.pow 3).const_mul d.cLLL).div_const 3)
  have h₂ := ((((((hu.pow 2).const_mul d.cUU).div_const 2).add
    ((hu.const_mul d.cUW).mul hw)).add ((hu.const_mul d.cUL).mul hl)).add
    ((hw.const_mul d.cWL).mul hl)).add (((hl.pow 2).const_mul d.cLL).div_const 2)
  have h₁ := ((hu.const_mul d.rU).add (hw.const_mul d.rW)).add (hl.const_mul d.rL)
  convert ((h₄.add h₃').add h₂).add h₁ using 1
  · funext s
    simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    rfl
  norm_num [du,dw,dl]
  ring

omit [CharZero 𝕜] in
theorem constraint_path (hu : HasDerivAt u U t) (hw : HasDerivAt w W t)
    (hl : HasDerivAt l L t) :
    HasDerivAt (fun s => d.constraint (u s) (w s) (l s))
      (2*w t*U + 2*u t*W + d.normal (l t)*L) t := by
  have h := ((hu.const_mul 2).mul hw).sub
    ((((hl.pow 2).const_mul d.T).sub (hl.const_mul d.middle)).add_const d.offset)
  convert h using 1
  · funext s
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
    rfl
  norm_num [normal]
  ring

theorem lagrange_path (hu : HasDerivAt u U t) (hw : HasDerivAt w W t)
    (hl : HasDerivAt l L t) (hg : HasDerivAt g G t) :
    let x : Point 𝕜 := ⟨u t,w t,l t,g t⟩
    HasDerivAt (fun s => d.lagrange ⟨u s,w s,l s,g s⟩)
      (d.Gu x*U + d.Gw x*W + d.Gl x*L + d.E0 x*G) t := by
  dsimp only
  convert (d.potential_path hu hw hl).add (hg.mul (d.constraint_path hu hw hl)) using 1
  · rfl
  simp only [Gu,Gw,Gl,E0]
  ring

end Input

end
end MultiplicationBudget.AQuadric
