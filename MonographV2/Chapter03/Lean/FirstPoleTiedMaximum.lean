import FirstPoleTiedProjections
import FirstPoleTiedNormalize

/-! Intrinsic descriptions of the four principal regions. The priority within each block only constrains residues preceding the selected unit. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 4300000


open IsLocalRing
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {z : Fin 11 → K} {h s : Bool} {R S : K}

def topIdx : Fin 3 → Fin 11 := ![2,5,6]

def AtScale (V : Valuation K Γ) (small : Bool) (a : K) :=
  if small then V a<1 else a=1

theorem AtScale.le {a : K} (d : AtScale V h a) : V a≤1 := by
  cases h
  · change a=1 at d
    rw [d,map_one]
  exact le_of_lt (show V a<1 from d)

theorem AtScale.value {a : K} (d : AtScale V h a) : ground V a=bit h := by
  cases h
  · change a=1 at d
    rw [d]
    exact ground_one V
  exact ground_small V d

structure Chart (V : Valuation K Γ) (h s : Bool) (R S : K) (z : Fin 11 → K) : Prop where
  nonR : R≠0
  nonS : S≠0
  r : AtScale V h R
  t : AtScale V s S
  a : z 0≠0
  b : z 1≠0
  bound : Bounded V z
  guard : inherited V z
  eq : ∀ j,liftRow R S z j=0

theorem Chart.initial (q : Chart V h s R S z) :
    ∀ j,evalTerms (face ⟨h,s,hasPole V (z 7),hasPole V (z 8)⟩ j) (picture V z)=0 :=
  principal V R S z h s q.r.le q.t.le q.r.value q.t.value q.bound q.eq

structure Axis (V : Valuation K Γ) (z : Fin 11 → K) (I : Fin 3 → Fin 11) (i : Fin 3) : Prop where
  atOne : z (I i)=1
  prior : ∀ j,j < i → V (z (I j))<1

inductive Direction (V : Valuation K Γ) (z : Fin 11 → K) : Bool → Bool → Prop where
  | ma (a : z 0=1) (odd : ∃ i,V (z (oddIdx i))=1) : Direction V z false false
  | m (i : Fin 3) (a : V (z 0)<1) (o : Axis V z oddIdx i) : Direction V z false false
  | n (i j : Fin 3) (d : Axis V z midIdx i) (o : Axis V z oddIdx j) :
      Direction V z true false
  | p (i j : Fin 3) (x : Axis V z topIdx i) (o : Axis V z oddIdx j) :
      Direction V z false true
  | q (i j k : Fin 3) (x : Axis V z topIdx i) (d : Axis V z midIdx j)
      (o : Axis V z oddIdx k) : Direction V z true true

inductive Projected : Prop where
  | intro {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
      (V : Valuation K Γ) (hc : CharP (ResidueField V.valuationSubring) 31)
      (h s : Bool) (R S : K) (z : Fin 11 → K)
      (c : Chart V h s R S z) (d : Direction V z h s) : Projected

def divide (γ δ : K) (x : Fin 11 → K) : Fin 11 → K :=
  ![x 0/δ,x 1/γ,x 2,x 3/δ,x 4/γ,x 5,x 6,x 7,x 8,x 9/δ,x 10/γ]

theorem divide_eq {γ δ : K} (g : γ≠0) (d : δ≠0) (x : Fin 11 → K) :
    liftVec γ δ (divide γ δ x)=x := by
  funext i
  fin_cases i <;> first | rfl | exact mul_div_cancel₀ _ d | exact mul_div_cancel₀ _ g

theorem divide_odd (γ δ : K) (x : Fin 11 → K) (i : Fin 3) :
    divide γ δ x (oddIdx i)=x (oddIdx i)/γ := by fin_cases i <;> rfl
theorem divide_mid (γ δ : K) (x : Fin 11 → K) (i : Fin 3) :
    divide γ δ x (midIdx i)=x (midIdx i)/δ := by fin_cases i <;> rfl
theorem divide_top (γ δ : K) (x : Fin 11 → K) (i : Fin 3) :
    divide γ δ x (topIdx i)=x (topIdx i) := by fin_cases i <;> rfl

variable {k : Fin 9} {x : Fin 11 → K}

theorem Physical.ordinary (p : Physical V k x) : Bounded V x := by
  intro i a b
  fin_cases i
  · exact p.bound 0
  · exact p.bound 1
  · exact p.bound 6
  · exact p.bound 4
  · exact p.bound 2
  · exact p.bound 7
  · exact p.bound 8
  · exact (a rfl).elim
  · exact (b rfl).elim
  · exact p.bound 5
  · exact p.bound 3

theorem Physical.odd (p : Physical V k x) (i : Fin 3) : V (x (oddIdx i))≤1 := by
  exact p.ordinary _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem Physical.mid (p : Physical V k x) (i : Fin 3) : V (x (midIdx i))≤1 := by
  exact p.ordinary _ (by fin_cases i <;> decide) (by fin_cases i <;> decide)

theorem Physical.base (p : Physical V k x) : Chart V false false 1 1 x := by
  refine ⟨one_ne_zero,one_ne_zero,rfl,rfl,p.a,p.b,p.ordinary,p.guard,?_⟩
  intro j
  have l : liftVec 1 1 x=x := by
    funext i
    fin_cases i <;> first | rfl | exact one_mul _
  have e := lift_identity x (show (1:K)^2=1*1 by simp) (show (1:K)^2=1 by simp) j
  rw [l,p.eq j,one_pow,one_pow,one_mul,one_mul] at e
  exact e.symm

theorem Physical.patch (p : Physical V k x) {γ δ : K}
    (ng : γ≠0) (nd : δ≠0) (g : γ^2=R*δ) (e : δ^2=S)
    (hr : AtScale V h R) (hs : AtScale V s S)
    (bo : ∀ i,V (x (oddIdx i)/γ)≤1) (bm : ∀ i,V (x (midIdx i)/δ)≤1) :
    Chart V h s R S (divide γ δ x) := by
  have nr : R≠0 := by
    intro h
    exact pow_ne_zero 2 ng (g.trans (by rw [h,zero_mul]))
  have ns : S≠0 := e ▸ pow_ne_zero 2 nd
  refine ⟨nr,ns,hr,hs,div_ne_zero p.a nd,div_ne_zero p.b ng,?_,?_,?_⟩
  · intro i u c
    fin_cases i
    · exact bm 0
    · exact bo 0
    · exact p.bound 6
    · exact bm 1
    · exact bo 1
    · exact p.bound 7
    · exact p.bound 8
    · exact (u rfl).elim
    · exact (c rfl).elim
    · exact bm 2
    · exact bo 2
  · intro a ha
    apply p.guard a
    change (a:K)=(x 3/δ)/(x 0/δ*x 5) at ha
    rw [ha,div_eq_mul_inv (x 3),div_eq_mul_inv (x 0),mul_comm (x 3) δ⁻¹,
        mul_comm (x 0) δ⁻¹,mul_assoc δ⁻¹]
    exact mul_div_mul_left _ _ (inv_ne_zero nd)
  exact lift_zero _ ng nd g e (by rw [divide_eq ng nd]; exact p.eq)

#print axioms AtScale.le
#print axioms AtScale.value
#print axioms Chart.initial
#print axioms divide_eq
#print axioms Physical.ordinary
#print axioms Physical.base
#print axioms Physical.patch
end
end MultiplicationBudget.BReflection.Balanced
