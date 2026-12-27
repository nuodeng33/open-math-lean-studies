import FirstPeakOcticJetApplied
import FirstPeakFifthEquations
import FirstPeakOcticForceEnd
import FirstPeakOcticForceChoice
import FirstPeakOcticStrict

/-! The mixed target column has its full sixth weight. Its scale follows from three independent physical coefficients. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ : K}
    (hc : CenteredAtZero A.valuation)

omit [CharZero K] in
include hc in
theorem coefficient_unit :
    A.valuation (128*constants K 26-112*constants K 28*constants K 30+
      35*constants K 30^3)=1 := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let c (j : Fin 31) := liftTo A (constants K j) (FiniteLayer.unit_coeff hc j).le
  let p : A := 128*c 26-112*c 28*c 30+35*c 30^3
  have d (j : Fin 31) : residue A (c j)=red A (constants K j) := (red_of (c j)).symm
  have e : residue A p≠0 := by
    intro z
    apply Fifth.nonzero_label hc
    simp only [p,map_add,map_sub,map_mul,map_pow,map_ofNat,d] at z
    rw [Fifth.linearLabel,z,zero_div]
  have g := unit_read (read_scalar p) e
  change A.valuation (A.subtype p)=1 at g
  simp only [p,map_add,map_sub,map_mul,map_pow,map_ofNat] at g
  exact g

include hc in
theorem label_size (w : RowInput K)
    (h : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i) :
    A.valuation (principal (bare y w)).Q=A.valuation ρ^6 := by
  have e (i : Fin 31) (a : i.val%2=0) :
      y.coeff i.val=ρ^(32-i.val)*constants K i := by
    rw [h,target,StagesB.scale,dst₁,a,pow_zero,mul_one]
  have q : (principal (bare y w)).Q=
      ρ^6*(128*constants K 26-112*constants K 28*constants K 30+35*constants K 30^3)/128 := by
    change y.coeff 26-7*y.coeff 30*y.coeff 28/8+35*y.coeff 30^3/128=_
    have u : y.coeff 26=ρ^6*constants K 26 := e 26 (by decide)
    have m : y.coeff 28=ρ^4*constants K 28 := e 28 (by decide)
    have y0 : y.coeff 30=ρ^2*constants K 30 := e 30 (by decide)
    rw [u,m,y0]
    ring
  have n : A.valuation (128:K)=1 := by simpa using hc.integer_unit 128 (by decide)
  rw [q,map_div₀,map_mul,map_pow,coefficient_unit hc,n,mul_one,div_one]

include hc in
omit [CharZero K] in
theorem correction_size (z : Force.Powers A y ρ) (w : RowInput K) :
    A.valuation (principal (bare y w)).L=A.valuation (y.coeff 29) ∧
    A.valuation (principal (bare y w)).Z=A.valuation ρ^6 := by
  have m : A.valuation (8:K)=1 := by simpa using hc.integer_unit 8 (by decide)
  have n : A.valuation (512:K)=1 := by simpa using hc.integer_unit 512 (by decide)
  have u : A.valuation (y.coeff 30)=A.valuation ρ^2 := z.labels 30
  change A.valuation (-y.coeff 29/8)=_ ∧ A.valuation (-y.coeff 30^3/512)=_
  rw [map_div₀,map_div₀,A.valuation.map_neg,A.valuation.map_neg,map_pow,u,m,n,div_one,
    div_one,←pow_mul]
  exact ⟨rfl,rfl⟩

#print axioms coefficient_unit
#print axioms label_size
#print axioms correction_size
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Select the two companion scales and distinguish which single auxiliary column can survive. Equality cases of the companion bounds are retained. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Rates
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {R W U V : Γ}

structure Pattern (R W U V S T : Γ) : Prop where
  frame : Frame S T (R^2) W
  even : U≤S
  odd : V≤T
  directions :
    (V=T ∧ W*S^2<T ∧
       ((U=S ∧ T^2<S ∧ R^6<S) ∨ (T^2=S ∧ R^6<S) ∨ (T^2<S ∧ R^6=S))) ∨
    (U=S ∧ W*S^2=T ∧ T^2<S ∧ R^6<S)

theorem pattern (rp : 0<R) (wp : 0<W) (rs : R<1) (ws : W<R^3)
    (us : U<1) (vs : V<1) (m : Force.Bands R W U V) :
    Pattern R W U V U V ∨ Pattern R W U V U (W*U^2) ∨
      Pattern R W U V (V^2) V ∨ Pattern R W U V (R^6) V := by
  have aux {S : Γ} (h : W*max (S^2) (R^4)<V) : W*S^2<V :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le).trans_lt h
  have sq {a b : Γ} (h : a<b) : a^2<b^2 :=
    pow_lt_pow_left₀ h zero_le (by decide)
  have sqR : (R^3)^2=R^6 := (pow_mul R 3 2).symm
  cases m with
  | mixed more both sig =>
    obtain ⟨u,r⟩ := max_lt_iff.mp more
    exact .inl ⟨from_bounds rp wp rs ws us vs u.le r.le sig (aux both).le,le_rfl,le_rfl,
      .inl ⟨rfl,aux both,.inl ⟨rfl,u,r⟩⟩⟩
  | even more le _gap sig =>
    have r : R^6<U := (le_max_right _ _).trans_lt more
    have k : W*U^2<R^3 := (mul_le_of_le_one_right zero_le
      (pow_le_one₀ zero_le us.le)).trans_lt ws
    have x := ((sq k).trans_eq sqR).trans r
    have f : W*R^2≤U*(W*U^2) := by
      rw [mul_left_comm,←pow_succ' U 2]
      exact mul_le_mul_of_nonneg_left sig zero_le
    exact .inr (.inl ⟨from_bounds rp wp rs ws us
      (k.trans (pow_lt_one₀ zero_le rs (by decide))) x.le r.le f le_rfl,le_rfl,le,
      .inr ⟨rfl,rfl,x,r⟩⟩)
  | odd le gap both sig =>
    have r : R^6<V^2 := sqR.symm.le.trans_lt (sq gap)
    have f : W*R^2≤V^2*V := by rw [←pow_succ V 2];exact sig
    exact .inr (.inr (.inl ⟨from_bounds rp wp rs ws (pow_lt_one₀ zero_le vs (by decide))
      vs le_rfl r.le f (aux both).le,le,le_rfl,.inl ⟨rfl,aux both,.inr (.inl ⟨rfl,r⟩)⟩⟩))
  | target le gap both sig =>
    have r := (sq gap).trans_eq sqR
    have f : W*R^2≤R^6*V := by
      rw [show R^6=R^4*R^2 from pow_add R 4 2,mul_right_comm (R^4)]
      exact mul_le_mul_of_nonneg_right sig zero_le
    have d : W*(R^6)^2<V := by
      rw [←pow_mul]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one zero_le rs.le (by decide : 4≤6*2)) zero_le).trans_lt both
    exact .inr (.inr (.inr ⟨from_bounds rp wp rs ws (pow_lt_one₀ zero_le rs (by decide))
      vs r.le le_rfl f d.le,le,le_rfl,.inl ⟨rfl,d,.inr (.inr ⟨r,rfl⟩)⟩⟩))

#print axioms pattern
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
