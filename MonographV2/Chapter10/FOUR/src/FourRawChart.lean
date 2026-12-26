import SignBudget.Model
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section

def highPoly (a : ℝ) (h : Fin 7 → ℝ) (α : ℝ) : Poly :=
  let Y : Poly := X+C a
  Y^8+C (h 6)*Y^6+C (h 5)*Y^5+C (h 4)*Y^4+
    C (α+h 6*h 5/2)*Y^3+C (h 2)*Y^2+C (h 1)*Y+C (h 0)

def lowPoly (a : ℝ) (h : Fin 7 → ℝ) (r : Fin 5 → ℝ) (v w z : ℝ) : Poly :=
  let Y : Poly := X+C a
  C v*Y^6+C w*Y^5+C (r 4)*Y^4+
    C (z+(h 6*w+h 5*v)/2)*Y^3+C (r 2)*Y^2+C (r 1)*Y+C (r 0)

theorem span_chart_feasible (l a : ℝ) (h : Fin 7 → ℝ) (r : Fin 5 → ℝ)
    (α e F G : ℝ) :
    Feasible 4 (C l * ((highPoly a h α)^2 +
      lowPoly a h r (-2*e*F) (-2*e*G) (α*e^2-2*F*G))) := by
  let Y : Poly := X+C a
  let S0 := degreeLE ℝ 1
  have h0 : Built 0 S0 := .start
  have hY : Y ∈ S0 := S0.add_mem h0.x_mem (h0.const_mem a)
  let S1 := step S0 Y Y
  have h1 : Built 1 S1 := h0.gate hY hY
  have hY2 : Y^2 ∈ S1 := by rw [pow_two]; exact made _ _ _
  let S2 := step S1 (Y^2) (Y^2)
  have h2 : Built 2 S2 := h1.gate hY2 hY2
  have hY' : Y ∈ S2 := old (old hY _ _) _ _
  have hY2' : Y^2 ∈ S2 := old hY2 _ _
  have hY4 : Y^4 ∈ S2 := by rw [show Y^4=(Y^2)*(Y^2) by ring]; exact made _ _ _
  let L := Y^4+C (h 6/2+1)*Y^2+C (h 5/2-α/2)*Y
  let R := Y^4+C (h 6/2-1)*Y^2+C (h 5/2+α/2)*Y
  have hL : L ∈ S2 := S2.add_mem (S2.add_mem hY4 (scale _ hY2')) (scale _ hY')
  have hR : R ∈ S2 := S2.add_mem (S2.add_mem hY4 (scale _ hY2')) (scale _ hY')
  let S3 := step S2 L R
  have h3 : Built 3 S3 := h2.gate hL hR
  have hN : L*R ∈ S3 := made _ _ _
  have hH : highPoly a h α ∈ S3 := by
    have he : highPoly a h α = L*R +
        C (h 4-((h 6/2)^2-1))*Y^4+
        C (h 2-((h 5/2)^2-(α/2)^2))*Y^2+C (h 1)*Y+C (h 0) := by
      apply Polynomial.funext
      intro x
      simp only [highPoly,L,R,Y,eval_add,eval_mul,eval_pow,eval_C,eval_X]
      ring
    rw [he]
    exact S3.add_mem (S3.add_mem (S3.add_mem (S3.add_mem hN (scale _ (old hY4 _ _)))
      (scale _ (old hY2' _ _))) (scale _ (old hY' _ _))) (h3.const_mem _)
  let D := C e*Y^4+C (F+e*h 6/2)*Y^2+C (G+e*h 5/2)*Y
  have hD : D ∈ S3 := old (S2.add_mem (S2.add_mem (scale _ hY4) (scale _ hY2')) (scale _ hY')) _ _
  let H := highPoly a h α+C (e^2/2)
  have hHH : H ∈ S3 := S3.add_mem hH (h3.const_mem _)
  let U := H+D
  let V := H-D
  have hU : U ∈ S3 := S3.add_mem hHH hD
  have hV : V ∈ S3 := S3.sub_mem hHH hD
  let S4 := step S3 U V
  have h4 : Built 4 S4 := h3.gate hU hV
  have hQ : (highPoly a h α)^2 +
      lowPoly a h r (-2*e*F) (-2*e*G) (α*e^2-2*F*G) = U*V +
      C (r 4-e^2*h 4+(F+e*h 6/2)^2)*Y^4+
      C (r 2-e^2*h 2+(G+e*h 5/2)^2)*Y^2+
      C (r 1-e^2*h 1)*Y+C (r 0-e^2*h 0-e^4/4) := by
    apply Polynomial.funext
    intro x
    simp only [U,V,H,D,highPoly,lowPoly,Y,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X]
    ring
  refine ⟨S4,h4,scale _ ?_⟩
  rw [hQ]
  exact S4.add_mem (S4.add_mem (S4.add_mem (S4.add_mem (made _ _ _)
    (scale _ (old (old hY4 _ _) _ _))) (scale _ (old (old hY2' _ _) _ _)))
    (scale _ (old (old hY' _ _) _ _))) (h4.const_mem _)
#print axioms span_chart_feasible
end
end MF01.FourBoundary
