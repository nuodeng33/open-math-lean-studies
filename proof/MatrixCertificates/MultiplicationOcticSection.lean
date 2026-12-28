module

public import MatrixCertificates.MultiplicationOcticBasis

@[expose] public section

namespace MultiplicationBudget.Classify32
open Polynomial HighStrip
noncomputable section

private theorem expand_octic (c a b e d : ℝ) :
    (G c+C a*X+C b*X^2)*(G c+C e*X+C d*X^2) =
    H c (b+d) ((a+e)+c*(b+d)) (a*d+b*e-c*(b*d+c*(a+e))) +
      C (b*d+c*(a+e))*G c + C (a*e)*X^2 := by
  simp only [H,G,map_add,map_mul,map_sub]
  ring

/-- Every compressed octic has a real two-factor section modulo the already
available quartic and quadratic, including all degenerate parameter values. -/
theorem octic_section (c u v w : ℝ) :
    ∃ a b e d s t : ℝ, (G c+C a*X+C b*X^2)*(G c+C e*X+C d*X^2) =
      H c u v w+C s*G c+C t*X^2 := by
  let b := (u+1)/2
  let d := (u-1)/2
  let S := v-c*u
  let s := b*d+c*S
  let a := b*S-(w+c*s)
  let e := S-a
  refine ⟨a,b,e,d,s,a*e,?_⟩
  rw [expand_octic,show b+d=u by dsimp [b,d];ring,
    show a+e=S by dsimp [e];ring,
    show S+c*u=v by dsimp [S];ring,
    show a*d+b*e-c*(b*d+c*S)=w by dsimp [a,b,d,e,s,S];ring]

end
end MultiplicationBudget.Classify32
