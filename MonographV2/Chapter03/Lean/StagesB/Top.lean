module

public import StagesB.Move
public import Mathlib.Tactic.ComputeDegree

/-! The two directional degree-seven coefficients are independent linear
forms in the two directions. Both change by eight times the displacement. -/
@[expose] public section
namespace MultiplicationBudget.StagesB
open Polynomial AffineB
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 48000

variable {R : Type} [CommRing R]

structure Top (p : R[X]) (n : ℕ) (a : R) : Prop where
  cap : p.natDegree ≤ n
  value : p.coeff n = a

variable {p q : R[X]} {n m : ℕ} {a b : R}

lemma Top.add (hp : Top p n a) (hq : Top q n b) : Top (p+q) n (a+b) :=
  ⟨(natDegree_add_le ..).trans (max_le hp.cap hq.cap),
    by rw [coeff_add,hp.value,hq.value]⟩

lemma Top.low (hp : Top p n a) (hq : q.natDegree < n) : Top (p+q) n a :=
  ⟨(natDegree_add_le ..).trans (max_le hp.cap hq.le),
    by rw [coeff_add,hp.value,coeff_eq_zero_of_natDegree_lt hq,add_zero]⟩

lemma Top.mul (hp : Top p n a) (hq : Top q m b) : Top (p*q) (n+m) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hp.cap hq.cap),
    by rw [coeff_mul_add_eq_of_natDegree_le hp.cap hq.cap,hp.value,hq.value]⟩

variable (x : Labels R)

lemma top_rows :
    Top (p₀ (oct4 x)) 2 1 ∧ Top (p₁ (oct4 x)) 1 (x 13) ∧
    Top (p₀ (twelve4 x)) 3 1 ∧ Top (p₁ (twelve4 x)) 2 (x 15) := by
  simp only [oct4,twelve4,p₀_quad,p₁_quad]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals compute_degree!

lemma top_first :
    (p₁ (short x)).coeff 7 = x 13 + 2*x 15 := by
  obtain ⟨a,b,c,d⟩ := top_rows x
  let Y := twelve4 x + scalar (x 5)*oct4 x + u4 x
  have h₀ : Top (p₀ Y) 3 1 := by
    unfold Y
    rw [p₀_add,p₀_add]
    refine (c.low ?_).low ?_
    · simp only [p₀_mul,scalar,p₀_quad,oct4];compute_degree!
    simp only [u4,low4,p₀_quad];compute_degree!
  have h₁ : Top (p₁ Y) 2 (x 15) := by
    unfold Y
    rw [p₁_add,p₁_add]
    refine (d.low ?_).low ?_
    · simp only [p₁_mul,scalar,p₀_quad,p₁_quad,zero_mul,add_zero,oct4];compute_degree!
    simp only [u4,low4,p₁_quad];compute_degree!
  have hi := (a.mul h₁).add (b.mul h₀)
  have hj := a.mul h₀
  have hv : (p₀ (v4 x)).natDegree < 5 := by simp only [v4,low4,p₀_quad];compute_degree!
  have hw : (p₁ (v4 x)).natDegree < 4 := by simp only [v4,low4,p₁_quad];compute_degree!
  have hx := (c.mul (hi.low hw)).add (d.mul (hj.low hv))
  have hr : (p₁ (r4 x)).natDegree < 7 := by simp only [r4,low4,p₁_quad];compute_degree!
  have hm : (p₁ (scalar (x 10)*oct4 x)).natDegree < 7 := by
    simp only [p₁_mul,scalar,p₀_quad,p₁_quad,zero_mul,add_zero,oct4];compute_degree!
  have he := ((hx.low hm).low hr).value
  change (p₁ (twelve4 x * (oct4 x * Y + v4 x) + scalar (x 10)*oct4 x + r4 x)).coeff 7 = _
  rw [p₁_add,p₁_add,p₁_mul,p₁_add,p₁_mul,p₀_add (oct4 x * Y) (v4 x),p₀_mul (oct4 x) Y,he]
  ring

theorem direction_rows : H x 29 = x 13+2*x 15 ∧ H x 30 = x 21+2*x 23 := by
  have h : H (exchange x) 29 = x 21 + 2*x 23 := by
    rw [compressed]
    exact top_first (exchange x)
  rw [H_exchange] at h
  refine ⟨?_,h⟩
  rw [compressed]
  exact top_first x

end
end MultiplicationBudget.StagesB
