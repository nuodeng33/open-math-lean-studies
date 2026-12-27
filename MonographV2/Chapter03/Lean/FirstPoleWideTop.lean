import FirstPoleZero

/-! Homogeneity of the three highest remainder rows under simultaneous scaling of the four displacements and quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

def Top (T V W L P O : K[X]) (t c s r : K) : Prop :=
  let e := P.coeff 11
  0 = O.coeff 11-t*(P.coeff 7-e*V.coeff 4)+s*e*W.coeff 2-c*e+2*s*r ∧
  0 = O.coeff 10-t^2*L.coeff 6+2*c*s+r^2-W.coeff 2*s^2-
    s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e+
    t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) ∧
  0 = O.coeff 9-t^2*L.coeff 5+c*(2*r-V.coeff 6*e)-W.coeff 1*s^2+
    2*V.coeff 6*s*r-s*(P.coeff 7-e*T.coeff 8)-r*P.coeff 8+
    t*(V.coeff 5*P.coeff 8-P.coeff 5-W.coeff 2*P.coeff 7+
      e*(T.coeff 6-W.coeff 0*V.coeff 6-T.coeff 9*V.coeff 5))+r*e*T.coeff 9
variable {T V W L P O : K[X]} {t c s r : K}

theorem Top.scaled (h : Top T V W L P O t c s r) (z : K) :
    Top T V W L (C z*P) (C (z^2)*O) (z*t) (z*c) (z*s) (z*r) := by
  obtain ⟨a,b,d⟩ := h
  unfold Top
  simp only [coeff_C_mul]
  refine ⟨?_,?_,?_⟩
  · linear_combination z^2*a
  · linear_combination z^2*b
  linear_combination z^2*d

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {u : Γ}

structure Integral (v : Valuation K Γ) (u : Γ) (T V W L P O : K[X]) : Prop where
  t : (parityGrade v u).Good T
  v0 : (parityGrade v u).Good V
  w : (parityGrade v u).Good W
  l : (parityGrade v u).Good L
  p : (parityGrade v u).Good P
  o : (parityGrade v u).Good O

theorem Integral.scaled (a : Integral v u T V W L P O) {z : K} (h : v z≤1) :
    Integral v u T V W L (C z*P) (C (z^2)*O) := by
  let g := parityGrade v u
  have p : g.pure 0 z := ⟨h,fun i => False.elim (by omega)⟩
  have q : g.pure 0 (z^2) :=
    ⟨by rw [map_pow];exact pow_le_one₀ zero_le h,fun i => False.elim (by omega)⟩
  exact ⟨a.t,a.v0,a.w,a.l,g.good_mul (g.constant p) a.p,g.good_mul (g.constant q) a.o⟩

theorem Top.first_bounds (h : Top T V W L P O t c s r) (a : Integral v u T V W L P O)
    (two : v 2=1) (ht : v t≤1) (large : 1<size v s r) :
    1<v s ∧ v r≤1 ∧ v c≤v s ∧ v (2*c-W.coeff 2*s)≤1 ∧ v (s*W.coeff 1)≤u := by
  have b := row_bounds v T V W L P O t c s r two (fun i => (a.t i).1)
    (fun i => (a.v0 i).1) (fun i => (a.w i).1) (fun i => (a.l i).1)
    (fun i => (a.p i).1) (fun i => (a.o i).1) ht large h
  obtain ⟨s0,r0,c0,k,_⟩ := lower_pivots v two b large
  have l := odd_pivots v u T V W L P O t c s r a.t a.v0 a.w a.l a.p a.o s0 c0 ht two h
  exact ⟨s0,r0,c0,k,l.2⟩

#print axioms Top.scaled
#print axioms Integral.scaled
#print axioms Top.first_bounds
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
