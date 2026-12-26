module

public import AQuadricAxis.Eliminant
public import AQuadricResultant.System
public import Mathlib.Tactic.LinearCombination

/-! A concrete system solution on an axis has a common root of the corresponding
axis polynomials at the same zero of c. Coprimality excludes all such points. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric.Input
open Polynomial AQuadricAxis
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K] (d : Input K)

theorem u_axis_necessity (hk : d.κ ≠ 0) (l w g : K) (hs : d.system ⟨0,w,l,g⟩) :
    d.resultantPencil.c.eval l = 0 ∧
      ((uF d.resultantPencil).eval (C w)).eval l = 0 ∧
      ((uG d.resultantPencil).eval (C w)).eval l = 0 := by
  obtain ⟨h0,hu,hw,hl⟩ := (d.high_iff _ hk).1 ((d.high_system _ hk).2 hs)
  have hc : d.conic l = 0 := by simpa [E0,constraint] using h0
  let p := d.resultantPencil
  refine ⟨by rw [d.pencil_c_eval,hc,zero_div], ?_, ?_⟩
  · rw [uF_eval]
    change d.dw 0 w l + 2*g*0 = 0 at hw
    rw [←d.pencil_dw] at hw
    simpa [AQuadricResultant.dw] using hw
  · have hU : AQuadricResultant.du p l 0 w + 2*g*w = 0 := by
      rw [d.pencil_du]
      exact hu
    have hL : AQuadricResultant.dl p l 0 w - 2*g*p.c.derivative.eval l = 0 := by
      change d.dl 0 w l + g*d.normal l = 0 at hl
      rw [d.pencil_dl,d.pencil_c_deriv]
      linear_combination hl
    rw [uG_eval]
    simp [AQuadricResultant.du,AQuadricResultant.dl] at hU hL
    linear_combination p.c.derivative.eval l*hU+w*hL

theorem w_axis_necessity (hk : d.κ ≠ 0) (l u g : K) (hs : d.system ⟨u,0,l,g⟩) :
    d.resultantPencil.c.eval l = 0 ∧
      ((wF d.resultantPencil).eval (C u)).eval l = 0 ∧
      ((wG d.resultantPencil).eval (C u)).eval l = 0 := by
  obtain ⟨h0,hu,hw,hl⟩ := (d.high_iff _ hk).1 ((d.high_system _ hk).2 hs)
  have hc : d.conic l = 0 := by simpa [E0,constraint] using h0
  let p := d.resultantPencil
  refine ⟨by rw [d.pencil_c_eval,hc,zero_div], ?_, ?_⟩
  · rw [wF_eval]
    change d.du u 0 l + 2*g*0 = 0 at hu
    rw [←d.pencil_du] at hu
    simp [AQuadricResultant.du] at hu
    linear_combination hu
  · have hW : AQuadricResultant.dw p l u 0 + 2*g*u = 0 := by
      rw [d.pencil_dw]
      exact hw
    have hL : AQuadricResultant.dl p l u 0 - 2*g*p.c.derivative.eval l = 0 := by
      change d.dl u 0 l + g*d.normal l = 0 at hl
      rw [d.pencil_dl,d.pencil_c_deriv]
      linear_combination hl
    rw [wG_eval]
    simp [AQuadricResultant.dw,AQuadricResultant.dl] at hW hL
    linear_combination p.c.derivative.eval l*hW+u*hL

/-- Every actual solution falls in the chart if the two axis resultants
are coprime to c. Nothing is assumed about lower residual rows. -/
theorem system_open_of_axis_coprime [IsAlgClosed K] (hk : d.κ ≠ 0) (ha : d.axis ≠ 0)
    (hU : IsCoprime d.resultantPencil.c (uResultant d.resultantPencil))
    (hW : IsCoprime d.resultantPencil.c (wResultant d.resultantPencil))
    (x : Point K) (hs : d.system x) : d.conic x.l ≠ 0 := by
  intro hc
  have he := ((d.high_system x hk).2 hs).1
  have huw : x.u*x.w = 0 := by
    simp only [E0,constraint,hc,sub_zero,mul_assoc] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  rcases mul_eq_zero.mp huw with hu | hw
  · have h : d.system ⟨0,x.w,x.l,x.g⟩ := by
      rw [←hu]
      exact hs
    obtain ⟨h0,h1,h2⟩ := d.u_axis_necessity hk _ _ _ h
    exact AResultant.Pencil.coprime_eval_ne_zero hU h0
      ((uResultant_eval_iff _ hk _).2 ⟨x.w,h1,h2⟩)
  · have h : d.system ⟨x.u,0,x.l,x.g⟩ := by
      rw [←hw]
      exact hs
    obtain ⟨h0,h1,h2⟩ := d.w_axis_necessity hk _ _ _ h
    exact AResultant.Pencil.coprime_eval_ne_zero hW h0
      ((wResultant_eval_iff _ ha _).2 ⟨x.u,h1,h2⟩)

def allSystemEquivOpen (hop : ∀ x, d.system x → d.conic x.l ≠ 0) :
    {x : Point K // d.system x} ≃ d.openSystemSolutions where
  toFun x := ⟨x.val,x.property,hop x.val x.property⟩
  invFun x := ⟨x.val,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Conditional exact count of the complete original four-row system.
Both axis-coprimality conditions are explicit. They are not asserted
generically here; no statement about the final three rows is made. -/
theorem card_systemSolutions [IsAlgClosed K] (hk : d.κ ≠ 0) (ht : d.T ≠ 0)
    (ha : d.axis ≠ 0) (hd : d.disc ≠ 0)
    (hQc : IsCoprime d.resultantPencil.Q d.resultantPencil.c)
    (hsep : d.resultantPencil.Q.Separable) (hdeg : d.resultantPencil.Q.natDegree = 22)
    (hU : IsCoprime d.resultantPencil.c (uResultant d.resultantPencil))
    (hW : IsCoprime d.resultantPencil.c (wResultant d.resultantPencil)) :
    Nat.card {x : Point K // d.system x} = 22 := by
  calc
    Nat.card {x : Point K // d.system x} = Nat.card d.openSystemSolutions :=
      Nat.card_congr (d.allSystemEquivOpen (d.system_open_of_axis_coprime hk ha hU hW))
    _ = 22 := d.card_openSystemSolutions hk ht ha hd hQc hsep hdeg

end
end MultiplicationBudget.AQuadric.Input
