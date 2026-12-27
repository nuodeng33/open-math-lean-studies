import FirstPeakOcticMidApplication
import Mathlib.Tactic.IntervalCases

/-! Every monomial comparison uses two scale constraints, the label bound, and the mixed product estimate. One exceptional comparison is made after squaring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {F : Frame Γ}

structure Cone (F : Frame Γ) : Prop where
  mixed : F.r^5*F.w≤F.a*F.b
  base : F.m*F.r^6≤F.a
  pair : F.m*F.b^2≤F.a
  swap : F.m*F.r^3*F.w*F.a^2≤F.b

theorem Cone.permits (h : Cone F) : ∀ j ∈ primary.routes, F.cost j.2≤1 := by
  let z : Index := ⟨5,1,0,-1,-1,0,0⟩
  let d : Index := ⟨6,0,1,-1,0,0,0⟩
  let e : Index := ⟨0,0,1,-1,2,0,0⟩
  let c : Index := ⟨3,1,1,2,-1,0,0⟩
  have m : F.cost z≤1 := by
    rw [show F.cost z=F.r^5*F.w/(F.a*F.b) by
      norm_num [z,Frame.cost,div_eq_mul_inv,mul_inv,mul_assoc,mul_left_comm,mul_comm],div_le_one₀ (mul_pos F.ha F.hb)]
    exact h.mixed
  have n : F.cost d≤1 := by
    rw [show F.cost d=F.m*F.r^6/F.a by
      norm_num [d,Frame.cost,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm],div_le_one₀ F.ha]
    exact h.base
  have p : F.cost e≤1 := by
    rw [show F.cost e=F.m*F.b^2/F.a by
      norm_num [e,Frame.cost,div_eq_mul_inv];ac_rfl,div_le_one₀ F.ha]
    exact h.pair
  have q : F.cost c≤1 := by
    rw [show F.cost c=F.m*F.r^3*F.w*F.a^2/F.b by
      norm_num [c,Frame.cost,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm],div_le_one₀ F.hb]
    exact h.swap
  have joined {i : Index} (k : F.cost i≤1) : F.cost (z.add i)≤1 := by
    rw [F.join];exact (mul_le_of_le_one_left zero_le m).trans k
  intro j hj
  simp only [primary,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact m
  · exact n
  · exact p
  · exact q
  · exact joined m
  · exact joined n
  · exact joined q
  · exact joined p
  exact joined p

variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : K[X]} {ρ : K}


omit [CharZero K] in
theorem physical (t : Force.Powers A y ρ) {l : K}
    (s : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation l) (i : Fin 31) :
    A.valuation (y.coeff i.val)=A.valuation ρ^(32-i.val)*A.valuation l^(i.val%2) := by
  rw [t.labels,s]
  by_cases m : i.val%2=0
  · rw [ite_eq_left m,m,pow_zero,mul_one]
  rw [ite_eq_right m,show i.val%2=1 by omega,pow_one,show 32-i.val=3+(29-i.val) by omega,pow_add]
  ac_rfl

#print axioms Cone.permits
#print axioms physical
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid

/-! The thirty-one target slots and the shifted mixed coefficient have their predicted norms. This statement uses physical target data at every index. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
noncomputable section
set_option maxHeartbeats 16500000
set_option maxRecDepth 62000

open Polynomial OrderedB BRowBridge
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : K[X]} {w : RowInput K} {ρ l : K}

def labelCost {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (R W : Γ) (i : ℕ) :=
  R^(primaryLetters i).r*W^(primaryLetters i).w

omit [CharZero K] in
theorem read_cost (t : Force.Powers A y ρ)
    (s : A.valuation (y.coeff 29)=A.valuation ρ^3*A.valuation l)
    (i : ℕ) (hi : 11 ≤ i) (hj : i≤41) :
    A.valuation (raw y w i)=labelCost (A.valuation ρ) (A.valuation l) i := by
  interval_cases i
  · have k := physical t s 30
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 29
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · change A.valuation (Force.signal y)=_
    rw [t.lower,s]
    norm_num [labelCost,primaryLetters]
    rw [show A.valuation ρ^5=A.valuation ρ^3*A.valuation ρ^2 from pow_add _ 3 2]
    ac_rfl
  · have k := physical t s 28
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 25
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 26
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 23
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 24
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 22
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 21
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 0
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 1
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 2
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 3
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 4
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 5
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 6
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 7
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 8
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 9
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 10
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 11
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 12
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 13
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 14
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 15
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 16
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 17
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 18
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 19
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k
  · have k := physical t s 20
    norm_num [labelCost,primaryLetters,raw] at k ⊢
    exact k

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]
theorem first_labels (F : Frame Γ) (i : ℕ) (hi : 11 ≤ i) (hj : i≤41) :
    labelCost F.r F.w i=F.cost (primaryLetters i) := by
  interval_cases i <;> norm_num [Frame.cost,primaryLetters,labelCost]

theorem last_labels (F : Frame Γ) (i : ℕ) (hi : 11 ≤ i) (hj : i≤41) :
    labelCost F.r (F.r^4*F.w^2*F.p*F.q) i=F.cost (refinedLetters i) := by
  interval_cases i <;> norm_num [Frame.cost,primaryLetters,refinedLetters,labelCost]
  · rw [show F.r^7=F.r^3*F.r^4 from pow_add _ 3 4]
    simp only [mul_assoc]
  · rw [show F.r^9=F.r^5*F.r^4 from pow_add _ 5 4]
    simp only [mul_assoc]
  · rw [show F.r^11=F.r^7*F.r^4 from pow_add _ 7 4]
    simp only [mul_assoc]
  · rw [show F.r^13=F.r^9*F.r^4 from pow_add _ 9 4]
    simp only [mul_assoc]
  · rw [show F.r^15=F.r^11*F.r^4 from pow_add _ 11 4]
    simp only [mul_assoc]
  · rw [show F.r^35=F.r^31*F.r^4 from pow_add _ 31 4]
    simp only [mul_assoc]
  · rw [show F.r^33=F.r^29*F.r^4 from pow_add _ 29 4]
    simp only [mul_assoc]
  · rw [show F.r^31=F.r^27*F.r^4 from pow_add _ 27 4]
    simp only [mul_assoc]
  · rw [show F.r^29=F.r^25*F.r^4 from pow_add _ 25 4]
    simp only [mul_assoc]
  · rw [show F.r^27=F.r^23*F.r^4 from pow_add _ 23 4]
    simp only [mul_assoc]
  · rw [show F.r^25=F.r^21*F.r^4 from pow_add _ 21 4]
    simp only [mul_assoc]
  · rw [show F.r^23=F.r^19*F.r^4 from pow_add _ 19 4]
    simp only [mul_assoc]
  · rw [show F.r^21=F.r^17*F.r^4 from pow_add _ 17 4]
    simp only [mul_assoc]
  · rw [show F.r^19=F.r^15*F.r^4 from pow_add _ 15 4]
    simp only [mul_assoc]
  · rw [show F.r^17=F.r^13*F.r^4 from pow_add _ 13 4]
    simp only [mul_assoc]

omit [CharZero K] in
theorem residual_bound {v : Valuation K Γ} {a b x : K} {D : Γ}
    (p : 0<v a) (q : 0<v b) (h : v (a*x/b)≤D) :
    v x≤D*v b/v a := by
  rw [map_div₀,map_mul,div_le_iff₀ q] at h
  rw [le_div_iff₀ p,mul_comm];exact h

#print axioms read_cost
#print axioms first_labels
#print axioms last_labels
#print axioms residual_bound
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid
