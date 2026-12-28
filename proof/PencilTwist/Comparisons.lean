module

public import PencilTwist.OddTransfer
public import PencilTwist.Scale
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-! The two lower-level comparisons used before taking the pole at C. -/
namespace MultiplicationBudget.PencilTwist
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def q {K : Type*} [CommRing K] (x y : K) : K := x^2 - 2*y^2
def d {K : Type*} [CommRing K] (c p : K) : K := (c-p)^2 - 3*p^2
def rightB {K : Type*} [CommRing K] (a b c p : K) : K :=
  120*d c p + 30*a*c + 240*a*p - 54*a^2 + 12*b

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem q_ne (h : Anisotropic K) (x y : K) (hxy : x ≠ 0 ∨ y ≠ 0) : q x y ≠ 0 := by
  intro he
  obtain ⟨hx,hy⟩ := binary_two h x y he
  exact hxy.elim (· hx) (· hy)

omit [CharZero K] in
theorem d_ne (h : Anisotropic K) (c p : K) (hcp : c ≠ 0 ∨ p ≠ 0) : d c p ≠ 0 := by
  intro he
  obtain ⟨h₁,h₂⟩ := binary_three h (c-p) p he
  exact hcp.elim (· ((sub_eq_zero.mp h₁).trans h₂)) (· h₂)

omit [CharZero K] in
theorem q_quotient (x y l j : K) (h : q l j ≠ 0) :
    q ((l*x-2*j*y)/q l j) ((l*y-j*x)/q l j) = q x y / q l j := by
  unfold q at h ⊢
  field_simp
  ring

theorem cross_zero (h : Anisotropic K) (c p x y : K)
    (he : 120*d c p = 36*q x y) : c = 0 ∧ p = 0 ∧ x = 0 ∧ y = 0 := by
  obtain ⟨hc,hp,hx,hy⟩ := h (c-p) p x y (by
    apply mul_left_cancel₀ (by norm_num : (12:K) ≠ 0)
    unfold d q at he
    linear_combination he)
  exact ⟨(sub_eq_zero.mp hc).trans hp,hp,hx,hy⟩

theorem product_zero (h : Anisotropic K) (c p l j x y : K)
    (hcp : c ≠ 0 ∨ p ≠ 0) (he : 120*q l j*d c p = 36*q x y) :
    l = 0 ∧ j = 0 ∧ x = 0 ∧ y = 0 := by
  by_cases hlj : l ≠ 0 ∨ j ≠ 0
  · have hn := q_ne h l j hlj
    have hh : 120*d c p = 36*q ((l*x-2*j*y)/q l j) ((l*y-j*x)/q l j) := by
      rw [q_quotient _ _ _ _ hn,← mul_div_assoc]
      apply (eq_div_iff hn).mpr
      exact (by ring : 120*d c p*q l j = 120*q l j*d c p).trans he
    obtain ⟨hc,hp,_⟩ := cross_zero h _ _ _ _ hh
    exact (hcp.elim (· hc) (· hp)).elim
  · push Not at hlj
    have hz : q x y = 0 := by
      rw [hlj.1,hlj.2,show q (0:K) 0 = 0 by simp [q],mul_zero,zero_mul] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
    exact ⟨hlj.1,hlj.2,binary_two h x y hz⟩

variable (T : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T]
variable {E : Type} [Field E] [Algebra T E] [IsFractionRing T E]
local notation "ι" => algebraMap T E
local notation "ρ" => IsLocalRing.residue T

theorem integral_four (π : T) (hp : Irreducible π) (l j x y : E) :
    ∃ m : ℕ, ∃ l' j' x' y' : T,
      ι l' = l*(ι π)^m ∧ ι j' = j*(ι π)^m ∧ ι x' = x*(ι π)^m ∧ ι y' = y*(ι π)^m ∧
      (m = 0 ∨ ρ l' ≠ 0 ∨ ρ j' ≠ 0 ∨ ρ x' ≠ 0 ∨ ρ y' ≠ 0) := by
  obtain ⟨m,a,ha,hm⟩ := integral_tuple T π hp (![l,j,x,y] : Fin 4 → E)
  refine ⟨m,a 0,a 1,a 2,a 3,ha 0,ha 1,ha 2,ha 3,?_⟩
  rcases hm with h|⟨i,hi⟩
  · exact Or.inl h
  fin_cases i
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr (Or.inl hi))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))

variable [CharZero (IsLocalRing.ResidueField T)]

theorem comparison_A {A : E} (P : OddPole T A) (h : Anisotropic (IsLocalRing.ResidueField T))
    (c p l j x y : E) (hcp : c ≠ 0 ∨ p ≠ 0) :
    (A + 120*q l j)*d c p ≠ 36*q x y := by
  intro he
  obtain ⟨s,hs,a,b,ha,hb,hab⟩ := primitive_pair T c p hcp
  have hc : ρ (d a b) ≠ 0 := by
    simpa only [d,map_sub,map_pow,map_mul,map_ofNat] using d_ne h (ρ a) (ρ b) hab
  have hd : (A + 120*q l j)*ι (d a b) = 36*q (x/s) (y/s) := by
    rw [ha,hb] at he
    have h₁ : d (s*ι a) (s*ι b) = ι (d a b)*s^2 := by
      simp only [d,map_sub,map_pow,map_mul,map_ofNat]
      ring
    have h₂ : q (x/s) (y/s) = q x y / s^2 := by unfold q; field_simp
    rw [h₂,←mul_div_assoc]
    apply (eq_div_iff (pow_ne_zero 2 hs)).mpr
    rw [h₁,←mul_assoc] at he
    exact he
  obtain ⟨m,L,J,X,Y,hL,hJ,hX,hY,hm⟩ := integral_four T P.π P.prime l j (x/s) (y/s)
  let w := 36*q X Y - 120*q L J*d a b
  have hw : m = 0 ∨ ρ w ≠ 0 := by
    rcases hm with h0|hn
    · exact Or.inl h0
    right
    intro hz
    have eq : 120*q (ρ L) (ρ J)*d (ρ a) (ρ b) = 36*q (ρ X) (ρ Y) := by
      simp only [w,map_sub,q,d,map_pow,map_mul,map_ofNat] at hz
      exact (sub_eq_zero.mp hz).symm
    obtain ⟨e₁,e₂,e₃,e₄⟩ := product_zero h _ _ _ _ _ _ hab eq
    simp [e₁,e₂,e₃,e₄] at hn
  refine odd_pole_ne_even P m (d a b) w hc hw ?_
  simp only [w,map_sub,map_mul,map_ofNat,q,map_pow,hL,hJ,hX,hY]
  unfold q at hd
  rw [mul_comm 2 m,pow_mul]
  linear_combination ((ι P.π)^m)^2 * hd

theorem comparison_b {b : E} (P : OddPole T b) (h : Anisotropic (IsLocalRing.ResidueField T))
    (a : T) (c p x y : E) : rightB (ι a) b c p ≠ 36*q x y := by
  intro he
  obtain ⟨m,C,D,X,Y,hC,hD,hX,hY,hm⟩ := integral_four T P.π P.prime c p x y
  let w := 36*q X Y - 120*d C D - 30*a*C*P.π^m - 240*a*D*P.π^m + 54*a^2*(P.π^m)^2
  have hw : m = 0 ∨ ρ w ≠ 0 := by
    by_cases h0 : m = 0
    · exact Or.inl h0
    right
    intro hz
    have hp : ρ P.π = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr P.prime.not_isUnit
    simp only [w,map_add,map_sub,map_mul,map_pow,map_ofNat,hp,zero_pow h0,
      zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,add_zero] at hz
    have eq : 120*d (ρ C) (ρ D) = 36*q (ρ X) (ρ Y) := by
      simpa only [d,q,map_sub,map_mul,map_pow,map_ofNat] using (sub_eq_zero.mp hz).symm
    obtain ⟨e₁,e₂,e₃,e₄⟩ := cross_zero h _ _ _ _ eq
    simp [h0,e₁,e₂,e₃,e₄] at hm
  refine odd_pole_ne_even P m 12 w (by rw [map_ofNat];norm_num) hw ?_
  simp only [w,map_add,map_sub,map_mul,map_ofNat,q,d,map_pow,hC,hD,hX,hY]
  unfold rightB d q at he
  rw [mul_comm 2 m,pow_mul]
  linear_combination ((ι P.π)^m)^2 * he

#print axioms product_zero
#print axioms comparison_A
#print axioms comparison_b
end
end MultiplicationBudget.PencilTwist
