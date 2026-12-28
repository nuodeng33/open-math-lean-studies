import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The numerical and finite-dimensional step in the double vanishing criterion.
Here m = N - 4. All arithmetic assumptions on dimensions are over the naturals.
-/
open Module
noncomputable section
namespace NodeBound

theorem six_choose (m : ℕ) :
    720 * (m+8).choose 6 = (m+3)*(m+4)*(m+5)*(m+6)*(m+7)*(m+8) := by
  rw [show 720 = Nat.factorial 6 by decide, ← Nat.descFactorial_eq_factorial_mul_choose]
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,
    show m+8-5=m+3 by omega, show m+8-4=m+4 by omega,
    show m+8-3=m+5 by omega, show m+8-2=m+6 by omega,
    show m+8-1=m+7 by omega, Nat.sub_zero]
  ring

theorem strict_polynomial (m : ℕ) :
    (m+4)^6 * (33*m^2+186*m+231) <
       11*(m+2)*(3*m+5) * (720 * (m+8).choose 6) := by
  rw [six_choose]
  have e : 11*(m+2)*(3*m+5) * ((m+3)*(m+4)*(m+5)*(m+6)*(m+7)*(m+8)) =
      (m+4)^6 * (33*m^2+186*m+231) +
      (1271424+2958960*m+2808020*m^2+1413028*m^3+
        409127*m^4+68506*m^5+6173*m^6+232*m^7) := by ring
  rw [e]
  exact Nat.lt_add_of_pos_right (by positivity)

theorem numerical {m s w h : ℕ} (size : 1320*s ≤ (m+4)^6)
    (jet : 4*w*(m+2) ≤ (6*(m+2)+6)*s)
    (ev : 3*(m+2)*(3*m+5)*h ≤ (m+8)*(3*m+6)*s) :
    w+h < (m+8).choose 6 := by
  have hj := Nat.mul_le_mul_left (3*(3*m+5)) jet
  have he := Nat.mul_le_mul_left 4 ev
  have hs := Nat.mul_le_mul_left (33*m^2+186*m+231) size
  have hp := strict_polynomial m
  apply Nat.lt_of_mul_lt_mul_left (a := 7920*(m+2)*(3*m+5))
  linarith only [hj,he,hs,hp]

section Spaces
variable {K G D : Type} [Field K] [AddCommGroup G] [Module K G]
  [AddCommGroup D] [Module K D] [FiniteDimensional K G]

def restrictBelow (e : ℕ → G →ₗ[K] D) (W : Submodule K G) : ℕ → Submodule K G
  | 0 => W
  | i+1 => restrictBelow e W i ⊓ LinearMap.ker (e i)

def atStep (e : ℕ → G →ₗ[K] D) (W : Submodule K G) (i : ℕ) :=
  LinearMap.range ((e i).domRestrict (restrictBelow e W i))

omit [FiniteDimensional K G] in
theorem step_iff (e : ℕ → G →ₗ[K] D) (W : Submodule K G) (i : ℕ) (x : G) :
    x ∈ restrictBelow e W i ↔ x ∈ W ∧ ∀ j < i, e j x = 0 := by
  induction i with
  | zero => simp [restrictBelow]
  | succ i ih =>
    rw [restrictBelow,Submodule.mem_inf,ih,LinearMap.mem_ker]
    simp only [Nat.forall_lt_succ_right,and_assoc]

theorem step_sum (e : ℕ → G →ₗ[K] D) (W : Submodule K G) (r : ℕ) :
    (∑ i ∈ Finset.range r, finrank K (atStep e W i)) +
      finrank K (restrictBelow e W r) = finrank K W := by
  induction r with
  | zero => rw [Finset.range_zero, Finset.sum_empty, zero_add, restrictBelow]
  | succ i ih =>
    let A := restrictBelow e W i
    let g := (e i).domRestrict A
    have hk : (LinearMap.ker g).map A.subtype = restrictBelow e W (i+1) := by
      rw [restrictBelow]
      exact Submodule.map_comap_subtype A (LinearMap.ker (e i))
    have hn := (A.equivSubtypeMap (LinearMap.ker g)).finrank_eq
    rw [hk] at hn
    rw [Finset.sum_range_succ, Nat.add_assoc, ← hn]
    rw [show atStep e W i = LinearMap.range g from rfl, g.finrank_range_add_finrank_ker]
    exact ih

theorem exhausted (e : ℕ → G →ₗ[K] D)
    (sep : ∀ x, (∀ i < 6, e i x = 0) → x = 0) (W : Submodule K G) :
    ∑ i ∈ Finset.range 6, finrank K (atStep e W i) = finrank K W := by
  have h : restrictBelow e W 6 = ⊥ := by
    refine bot_unique fun x hx => ?_
    exact sep x ((step_iff _ _ _ _).mp hx).2
  have hs := step_sum e W 6
  rw [h] at hs
  simpa using hs

theorem dim_dual (W R : Submodule K G) (q : G ≃ₗ[K] Dual K G)
    (orth : ∀ x ∈ R, ∀ w ∈ W, q x w = 0) :
    finrank K R + finrank K W ≤ finrank K G := by
  have h : R.map q.toLinearMap ≤ W.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (orth x hx)
  have he := (Submodule.equivMapOfInjective q.toLinearMap q.injective R).finrank_eq
  rw [he,add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans_eq
    (Subspace.finrank_add_finrank_dualAnnihilator_eq W)

/-- A scalar growth inequality in each consecutive quotient and isotropy
give the vector-valued bound. Inputs need not share a choice of lift. -/
theorem jet_bound {m s : ℕ} (hd : finrank K G = 6*s)
    (e : ℕ → G →ₗ[K] D) (sep : ∀ x, (∀ i < 6, e i x = 0) → x = 0)
    (W R : Submodule K G) (q : G ≃ₗ[K] Dual K G)
    (orth : ∀ x ∈ R, ∀ w ∈ W, q x w = 0)
    (gain : ∀ i < 6, 3*finrank K (atStep e W i)*(m+2) ≤
      finrank K (atStep e R i)*(m+2)+s) :
    4*finrank K W*(m+2) ≤ (6*(m+2)+6)*s := by
  have h := Finset.sum_le_sum (s := Finset.range 6)
    (fun i hi => gain i (Finset.mem_range.mp hi))
  rw [← Finset.sum_mul,← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_range, smul_eq_mul, exhausted e sep W, exhausted e sep R] at h
  have hl := dim_dual W R q orth
  rw [hd] at hl
  have hh := Nat.mul_le_mul_right (m+2) hl
  linarith only [h,hh]

variable {P : Type} [AddCommGroup P] [Module K P] [FiniteDimensional K P]

/-- Produce a nonzero element killed by evaluation and then the differential. -/
theorem double_zero {m s : ℕ} (hp : finrank K P = (m+8).choose 6)
    (hd : finrank K G = 6*s) (size : 1320*s ≤ (m+4)^6)
    (evalAt : P →ₗ[K] D) (grad : LinearMap.ker evalAt →ₗ[K] G)
    (e : ℕ → G →ₗ[K] D) (sep : ∀ x, (∀ i < 6, e i x = 0) → x = 0)
    (R : Submodule K G) (q : G ≃ₗ[K] Dual K G)
    (orth : ∀ x ∈ R, ∀ w ∈ LinearMap.range grad, q x w = 0)
    (gain : ∀ i < 6, 3*finrank K (atStep e (LinearMap.range grad) i)*(m+2) ≤
      finrank K (atStep e R i)*(m+2)+s)
    (ev : 3*(m+2)*(3*m+5)*finrank K (LinearMap.range evalAt) ≤ (m+8)*(3*m+6)*s) :
    ∃ p : LinearMap.ker evalAt, p.val ≠ 0 ∧ grad p = 0 := by
  have hn := numerical size (jet_bound hd e sep _ R q orth gain) ev
  have he := evalAt.finrank_range_add_finrank_ker
  rw [hp] at he
  by_contra! h
  have inj : Function.Injective grad := by
    intro u v huv
    by_contra ne
    apply h (u-v)
    · intro hz
      apply ne
      exact sub_eq_zero.mp (Subtype.ext hz)
    · rw [map_sub,huv,sub_self]
  rw [LinearMap.finrank_range_of_inj inj] at hn
  omega

end Spaces
end NodeBound
