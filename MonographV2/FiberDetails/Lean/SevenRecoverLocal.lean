import SevenRecoverTangent
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A direct inverse of all six rows with the arm exchange fixed. -/
namespace Chapter10.SevenEquality
noncomputable section
set_option maxHeartbeats 2100000

def orientedRows (p a b c d e u v h x y s t : ℝ) :=
  0<x ∧ p=x^2 ∧ a=2*x*s ∧ b=2*x*t ∧
  c=2*y*s-u*y^2 ∧ d=2*y*t-v*y^2 ∧ e=2*s*t-h*y^2

theorem local_reconstruction (p a b c d e u v h : ℝ) (hp : 0<p) (ha : a≠0)
    (hu : u≠0) (hh : h≠0) :
    let D := (a*b-2*p*e)/(2*h)
    let F := p*c+u*D
    let z := F/(p*a)
    let A := F^2-a^2*D
    let B := v*c-u*d-z*(v*a-u*b)
    (A=0 ∧ B=0 ↔ ∃ x y s t : ℝ, orientedRows p a b c d e u v h x y s t) ∧
    (∀ x y s t : ℝ, orientedRows p a b c d e u v h x y s t →
      x=√p ∧ y=√p*z ∧ s=a/(2*√p) ∧ t=b/(2*√p)) := by
  intro D F z A B
  have unique (x y s t : ℝ) (ok : orientedRows p a b c d e u v h x y s t) :
      x=√p ∧ y=√p*z ∧ s=a/(2*√p) ∧ t=b/(2*√p) := by
    obtain ⟨hx,ep,ea,eb,ec,_,ee⟩ := ok
    have root : x=√p := by rw [ep,Real.sqrt_sq hx.le]
    have hd : D=(x*y)^2 := by
      dsimp only [D]
      rw [ep,ea,eb,ee]
      field_simp
      ring
    have hf : F=a*(x*y) := by
      dsimp only [F]
      rw [ep,ec,hd,ea]
      ring
    refine ⟨root,?_,?_,?_⟩
    · dsimp only [z]
      rw [hf,←root,ep]
      field_simp
    · rw [ea,←root]
      field_simp
    · rw [eb,←root]
      field_simp
  have eq : (A=0 ∧ B=0) ↔
      c=a*z-u*p*z^2 ∧ d=b*z-v*p*z^2 ∧ e=a*b/(2*p)-h*p*z^2 :=
    (recovery_rows p a b c d e u v h hp ha hu hh).2.2.2.2
  have represent : orientedRows p a b c d e u v h (√p) (√p*z) (a/(2*√p)) (b/(2*√p)) ↔
      c=a*z-u*p*z^2 ∧ d=b*z-v*p*z^2 ∧ e=a*b/(2*p)-h*p*z^2 := by
    have hq := Real.sqrt_pos.mpr hp
    have hs := Real.sq_sqrt hp.le
    have qa : 2*√p*(a/(2*√p))=a := mul_div_cancel₀ _ (by positivity)
    have qb : 2*√p*(b/(2*√p))=b := mul_div_cancel₀ _ (by positivity)
    have qc : 2*(√p*z)*(a/(2*√p))=a*z := by field_simp
    have qd : 2*(√p*z)*(b/(2*√p))=b*z := by field_simp
    have qe : 2*(a/(2*√p))*(b/(2*√p))=a*b/(2*p) := by
      field_simp
      rw [hs,mul_comm b]
    unfold orientedRows
    rw [qa,qb,qc,qd,qe,mul_pow,hs]
    simp [hq,mul_assoc]
  refine ⟨⟨fun h0 => ⟨_,_,_,_,represent.mpr (eq.mp h0)⟩,?_⟩,unique⟩
  rintro ⟨x,y,s,t,H⟩
  obtain ⟨hx,hy,hs,ht⟩ := unique x y s t H
  rw [hx,hy,hs,ht] at H
  exact eq.mpr (represent.mp H)

#print axioms local_reconstruction
end
end Chapter10.SevenEquality
