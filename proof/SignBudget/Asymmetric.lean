module

public import Mathlib.Topology.Algebra.Polynomial
public import SignBudget.AsymCircuit

@[expose] public section

/-!
# Asymmetric four-product contact and its eight-product mirror pair

The contact choice and mirror construction are due to Nima
Sahraneshinsamani, MF-01, Theorem 3.2 and its two-phase bound, version
aab84c537aafc713edabb1b67ca3ab1687d30202.
This proof uses only the polynomial contact identities and compactness.
No assertion of monotonicity or optimality is needed.
-/

set_option autoImplicit false
open Set Polynomial
noncomputable section
namespace SignBudget.Asymmetric

def input : Poly := C (1/2) + C (1/2)*X

theorem input_feasible : Feasible 0 input :=
  ⟨_,Built.start,Submodule.add_mem _ (Built.start.const_mem _) (scale _ Built.start.x_mem)⟩

/-- Four products attain contact at least six at −1 and ten at +1.
Both remainder identities hold throughout the real line. -/
theorem contact :
    ∃ (P : Poly) (U V : ℝ → ℝ), Feasible 4 P ∧ Continuous U ∧ Continuous V ∧
      (∀ x : ℝ, P.eval x-1 = (1-x)^10*U x) ∧
      (∀ x : ℝ, P.eval x+1 = (1+x)^6*V x) := by
  obtain ⟨t,k,ht,hf,hk,hs⟩ := roots
  obtain ⟨Q,hQ,he⟩ := family_build hf hk hs
  let P := C (-1) + C (-4004/t) * (Q.comp input)
  have hp : Feasible 4 P := by
    obtain ⟨S,hS,hq⟩ := input_feasible.comp hQ
    exact ⟨S,hS,S.add_mem (hS.const_mem _) (scale _ hq)⟩
  let y : ℝ → ℝ := fun x => 1/2+1/2*x
  let U := fun x => (-4004/t)/2^10 * ((y x)^6+t*rightFactor (y x))
  let V := fun x => (-4004/t)/2^6 * ((y x-1)^10+t*leftFactor (y x))
  have hm (x : ℝ) : P.eval x = -1 + (-4004/t)*target t (y x) := by
    simp only [P,input,y,eval_add,eval_mul,eval_C,eval_X,eval_comp,he]
  refine ⟨P,U,V,hp,by unfold U rightFactor y;fun_prop,
    by unfold V leftFactor y;fun_prop,?_,?_⟩
  · intro x
    rw [hm,show target t (y x) =
      (y x-1)^10*((y x)^6+t*rightFactor (y x))-t/2002 by
        linarith only [right_factor t (y x)]]
    unfold U y
    field_simp
    ring
  · intro x
    rw [hm]
    unfold target V y
    ring

/-- The mirror exchanges the two endpoint orders, so their product
appears simultaneously in both remainders. -/
theorem mirrored :
    ∃ (P : Poly) (U V : ℝ → ℝ), Feasible 8 P ∧ Continuous U ∧ Continuous V ∧
      (∀ x : ℝ, P.eval x-1 = (1-x)^60*U x) ∧
      (∀ x : ℝ, P.eval x+1 = (1+x)^60*V x) := by
  obtain ⟨P,U,V,hP,hU,hV,hu,hv⟩ := contact
  have hneg : Feasible 4 (-P) := by
    obtain ⟨S,hS,hp⟩ := hP
    exact ⟨S,hS,S.neg_mem hp⟩
  let R := -(P.comp (-P))
  have hR : Feasible 8 R := by
    obtain ⟨S,hS,hp⟩ := hneg.comp hP
    exact ⟨S,hS,S.neg_mem hp⟩
  let F := fun x => -P.eval x
  have hc : Continuous F := P.continuous.neg
  refine ⟨R,(fun x => -(U x)^6*V (F x)),(fun x => -(V x)^10*U (F x)),hR,
    ((hU.pow 6).neg.mul (hV.comp hc)),((hV.pow 10).neg.mul (hU.comp hc)),?_,?_⟩
  · intro x
    have he : 1+F x = -((1-x)^10*U x) := by unfold F;linarith only [hu x]
    have hf := hv (F x)
    rw [he] at hf
    simp only [R,eval_neg,eval_comp]
    change -P.eval (F x)-1 = _
    rw [show -P.eval (F x)-1 = -(P.eval (F x)+1) by ring,hf]
    ring
  · intro x
    have he : 1-F x = (1+x)^6*V x := by unfold F;linarith only [hv x]
    have hf := hu (F x)
    rw [he] at hf
    simp only [R,eval_neg,eval_comp]
    change -P.eval (F x)+1 = _
    rw [show -P.eval (F x)+1 = -(P.eval (F x)-1) by ring,hf]
    ring

theorem upper_witness : ∃ (p : Poly) (C : ℝ), Feasible 8 p ∧ 0 < C ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Fits p δ (C*(1-δ)^60) := by
  obtain ⟨P,U,V,hP,hU,hV,hu,hv⟩ := mirrored
  obtain ⟨A,hA⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hU.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hV.continuousOn
  let C := max 1 (max A B)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨P,C,hP,hc,?_⟩
  intro δ hδ _
  refine ⟨by positivity,?_⟩
  intro x hx
  have hx' : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hn : -x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hf (z : ℝ) (hz : |z| ≤ C) : |(1-x)^60*z| ≤ C*(1-δ)^60 := by
    have hp := sub_nonneg.mpr hx.2
    rw [abs_mul,abs_pow,abs_of_nonneg hp,mul_comm]
    exact mul_le_mul hz (pow_le_pow_left₀ hp (sub_le_sub_left hx.1 1) 60)
      (by positivity) hc.le
  rw [hu,hv,←sub_eq_add_neg]
  have ha := hA x hx'
  have hb := hB (-x) hn
  rw [Real.norm_eq_abs] at ha hb
  exact ⟨hf _ (ha.trans ((le_max_left A B).trans (le_max_right _ _))),
    hf _ (hb.trans ((le_max_right A B).trans (le_max_right _ _)))⟩

theorem upper : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    E 8 δ ≤ C*(1-δ)^60 := by
  obtain ⟨p,C,hp,hc,he⟩ := upper_witness
  exact ⟨C,hc,fun δ hδ h1 => E_le hp (he δ hδ h1)⟩

end SignBudget.Asymmetric
