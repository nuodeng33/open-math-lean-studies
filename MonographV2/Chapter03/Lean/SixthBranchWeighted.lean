import BRowScheme
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Dilation with the weight of the ambient polynomial, including
remainders whose actual degrees drop. -/
namespace MF25.ReflectionSixthPacket.Dilation
open Polynomial MultiplicationBudget MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 25000
variable {E : Type} [Field E] {ρ : E} (hρ : ρ≠0)

def scale (ρ : E) (n : ℕ) (p : E[X]) := C (ρ^n)*p.comp (C ρ⁻¹*X)

theorem add (ρ : E) (n : ℕ) (p q : E[X]) :
    scale ρ n (p+q)=scale ρ n p+scale ρ n q := by
  rw [scale,scale,scale,add_comp,mul_add]

theorem mul (ρ : E) (m k : ℕ) (p q : E[X]) :
    scale ρ (m+k) (p*q)=scale ρ m p*scale ρ k q := by
  simp only [scale,mul_comp,pow_add,map_mul]
  ring

theorem times (ρ : E) (m k : ℕ) (a : E) (p : E[X]) :
    scale ρ (m+k) (C a*p)=C (ρ^m*a)*scale ρ k p := by
  rw [mul]
  simp [scale]

theorem constant (ρ : E) (n : ℕ) (a : E) : scale ρ n (C a)=C (ρ^n*a) := by
  rw [scale,C_comp,map_mul]

theorem bound (ρ : E) (n : ℕ) (p : E[X]) : (scale ρ n p).natDegree≤p.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [scale,coeff_C_mul,comp_C_mul_X_coeff,coeff_eq_zero_of_natDegree_lt hj,zero_mul,mul_zero]

include hρ
theorem top (n : ℕ) : scale ρ n (X^n)=X^n := by
  rw [scale,pow_comp,X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,←mul_pow,mul_inv_cancel₀ hρ]
  simp

theorem exact_slot (n j : ℕ) (h : j≤n) (p : E[X]) :
    (scale ρ n p).coeff j=ρ^(n-j)*p.coeff j := by
  rw [scale,coeff_C_mul,comp_C_mul_X_coeff,
    show ρ^n=ρ^(n-j)*ρ^j by rw [←pow_add,Nat.sub_add_cancel h]]
  calc
    _ = ρ^(n-j)*p.coeff j*(ρ^j*(ρ⁻¹)^j) := by ring
    _ = _ := by rw [←mul_pow,mul_inv_cancel₀ hρ,one_pow,mul_one]

theorem monomial (n j : ℕ) (h : j≤n) (a : E) :
    scale ρ n (C a*X^j)=C (ρ^(n-j)*a)*X^j := by
  have e := times ρ (n-j) j a (X^j)
  rw [Nat.sub_add_cancel h,top hρ] at e
  exact e

theorem centered {p : E[X]} {n : ℕ} (hp : Centered p n) (hn : 0<n) :
    Centered (scale ρ n p) n := by
  have ht : (scale ρ n p).coeff n=1 := by rw [exact_slot hρ _ _ le_rfl,hp.top];simp
  have hd := ((bound ρ n p).trans hp.degree.le).antisymm
    (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
  refine ⟨?_,hd,?_⟩
  · rw [Monic,leadingCoeff,hd,ht]
  · rw [nextCoeff_of_natDegree_pos (show 0<(scale ρ n p).natDegree by omega),hd,exact_slot hρ _ _ (Nat.sub_le _ _),
      hp.prev hn,mul_zero]

theorem division {d : E[X]} {m : ℕ} (hd : Centered d m) (hm : 0<m)
    (n : ℕ) (p : E[X]) :
    scale ρ (m+n) p /ₘ scale ρ m d=scale ρ n (p /ₘ d) ∧
    scale ρ (m+n) p %ₘ scale ρ m d=scale ρ (m+n) (p %ₘ d) := by
  have hd' := centered hρ hd hm
  apply div_modByMonic_unique _ _ hd'.monic
  refine ⟨?_,degree_lt_of_bound (bound _ _ _) hd'.monic hd'.degree (rem_bound hd.monic hd.degree hm)⟩
  rw [←mul,←add,modByMonic_add_div]

theorem big {Y T : E[X]} (ht : Centered T 12) :
    vOf (scale ρ 32 Y) (scale ρ 12 T)=scale ρ 8 (vOf Y T) ∧
    pOf (scale ρ 32 Y) (scale ρ 12 T)=scale ρ 20 (pOf Y T) := by
  have first : scale ρ 32 Y /ₘ scale ρ 12 T=scale ρ 20 (Y /ₘ T) :=
    (division hρ ht (by decide) 20 Y).1
  rw [vOf,pOf,first]
  exact division hρ ht (by decide) 8 (Y /ₘ T)

theorem small {Y T : E[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    wOf (scale ρ 32 Y) (scale ρ 12 T)=scale ρ 4 (wOf Y T) ∧
    lOf (scale ρ 32 Y) (scale ρ 12 T)=scale ρ 12 (lOf Y T) := by
  rw [wOf,lOf,(big hρ ht).1]
  exact division hρ (v_top hy ht) (by decide) 4 T

theorem fifth {Y T : E[X]} (hy : Centered Y 32) (ht : Centered T 12) :
    hOf (scale ρ 32 Y) (scale ρ 12 T)=ρ^5*hOf Y T := by
  rw [hOf,(big hρ ht).1,(small hρ hy ht).1,hOf]
  rw [exact_slot hρ 8 3 (by decide),exact_slot hρ 8 6 (by decide),
      exact_slot hρ 4 1 (by decide),exact_slot hρ 8 5 (by decide),exact_slot hρ 4 2 (by decide)]
  ring

#print axioms exact_slot
#print axioms centered
#print axioms division
#print axioms big
#print axioms small
#print axioms fifth
end
end MF25.ReflectionSixthPacket.Dilation
