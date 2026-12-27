import FirstPeakOcticJetApplied
import SecondOriginalUSlope
import SecondOriginalHighQuadratic
import FirstPeakLow

/-! All seven lower equations and the seventh quotient coefficient survive after setting the quotient constant to zero. The remaining three rows can be read at two integral points. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {y : K[X]} {w : RowInput K}

def atU (w : RowInput K) (j : K) := {w with u:=j}
def rowU (y : K[X]) (w : RowInput K) (j : K) :=
  adjusted (y.coeff 30) (y.coeff 29) (rows y (atU w j))

variable (m : Model v y w)
include m
theorem stable (i : Fin 11) (hi : i=0 ∨ 4≤ i.val) : rowU y w 0 i.val=0 := by
  let z := atU w 0
  have seven : (secS y z).coeff 7=0 := by
    have h : (secS y w).coeff 7=0 := congrFun m.solve 0
    rw [high_eq_seven m.center] at h ⊢
    exact h
  have same (j : ℕ) (hj : j=11 ∨ j=10 ∨ j=9 ∨ j=7 ∨ j=6 ∨ j=5 ∨ j=3) :
      (secRsub y z).coeff j=0 := by
    have a := m.residual j hj
    have e : secC y w=secC y z-C w.u := by
      change secV y z-(C z.x*wbar (secV y z) (secW y z)+C w.u)=
        secV y z-(C z.x*wbar (secV y z) (secW y z)+C 0)-C w.u
      rw [map_zero]
      ring
    rw [secRsub,coeff_sub,coeff_C_mul,e,coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero] at a
    rw [secRsub,coeff_sub,coeff_C_mul]
    exact a
  have e (j : Fin 11) (h : j=0 ∨ 4≤j.val) : rows y z j=0 := by
    fin_cases j
    · exact seven
    · exfalso;exact (by decide : ¬((1:Fin 11)=0 ∨ 4≤(1:Fin 11).val)) h
    · exfalso;exact (by decide : ¬((2:Fin 11)=0 ∨ 4≤(2:Fin 11).val)) h
    · exfalso;exact (by decide : ¬((3:Fin 11)=0 ∨ 4≤(3:Fin 11).val)) h
    · exact same 11 (by decide)
    · exact same 10 (by decide)
    · exact same 9 (by decide)
    · exact same 7 (by decide)
    · exact same 6 (by decide)
    · exact same 5 (by decide)
    · exact same 3 (by decide)
  change adjusted _ _ (rows y z) i.val=0
  fin_cases i <;> first
    | (simp at hi;done)
    | simp only [adjusted,e 0 (by decide),e 4 (by decide),e 5 (by decide),e 6 (by decide),e 7 (by decide),e 8 (by decide),e 9 (by decide),e 10 (by decide),mul_zero,add_zero,sub_zero]

omit m in
theorem u_linear (hy : Centered y 32) (hu : w.u≠0)
    (q1 : (secS y w).coeff 6=0) (q2 : (secS y w).coeff 5=0)
    (q3 : (secS y w).coeff 3=0) (i : Fin 11) (hi : i=1 ∨ i=2 ∨ i=3) :
    rowU y w 1 i.val+(w.u⁻¹-1)*rowU y w 0 i.val=0 := by
  let z := atU w 0
  let o := atU w 1
  obtain ⟨p1,p2,p3⟩ := u_displacement_slots hy w
  change (secS y w).coeff 6=(secS y z).coeff 6+w.f*w.u at p1
  change (secS y w).coeff 5=(secS y z).coeff 5+w.g*w.u at p2
  change (secS y w).coeff 3=(secS y z).coeff 3+
    ((lOf y (sectionT y w)).coeff 3-w.x*hOf y (sectionT y w))*w.u at p3
  obtain ⟨h1,h2,h3⟩ := u_displacement_slots hy o
  have a : (secS y o).coeff 6+(w.u⁻¹-1)*(secS y z).coeff 6=0 := by
    apply mul_left_cancel₀ hu
    rw [mul_zero,mul_add,←mul_assoc w.u (w.u⁻¹-1),mul_sub,mul_inv_cancel₀ hu]
    change (secS y o).coeff 6=(secS y z).coeff 6+w.f*1 at h1
    linear_combination q1-p1+w.u*h1
  have b : (secS y o).coeff 5+(w.u⁻¹-1)*(secS y z).coeff 5=0 := by
    apply mul_left_cancel₀ hu
    rw [mul_zero,mul_add,←mul_assoc w.u (w.u⁻¹-1),mul_sub,mul_inv_cancel₀ hu]
    change (secS y o).coeff 5=(secS y z).coeff 5+w.g*1 at h2
    linear_combination q2-p2+w.u*h2
  have c : (secS y o).coeff 3+(w.u⁻¹-1)*(secS y z).coeff 3=0 := by
    apply mul_left_cancel₀ hu
    rw [mul_zero,mul_add,←mul_assoc w.u (w.u⁻¹-1),mul_sub,mul_inv_cancel₀ hu]
    change (secS y o).coeff 3=(secS y z).coeff 3+
      ((lOf y (sectionT y w)).coeff 3-w.x*hOf y (sectionT y w))*1 at h3
    linear_combination q3-p3+w.u*h3
  rcases hi with rfl|rfl|rfl
  · exact a
  · exact b
  change (secS y o).coeff 3-algebraMap ℚ K (1/8)*
      (y.coeff 29*(secS y o).coeff 6+y.coeff 30*(secS y o).coeff 5)+
     (w.u⁻¹-1)*((secS y z).coeff 3-algebraMap ℚ K (1/8)*
      (y.coeff 29*(secS y z).coeff 6+y.coeff 30*(secS y z).coeff 5))=0
  linear_combination c-(algebraMap ℚ K (1/8))*(y.coeff 29*a+y.coeff 30*b)

theorem interpolation (hu : w.u≠0) (i : Fin 11) (hi : i=1 ∨ i=2 ∨ i=3) :
    rowU y w 1 i.val+(w.u⁻¹-1)*rowU y w 0 i.val=0 :=
  u_linear m.center hu (congrFun m.solve 1) (congrFun m.solve 2) (congrFun m.solve 3) i hi

#print axioms u_linear
#print axioms stable
#print axioms interpolation
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Error estimates at both integral test values of the quotient constant. The original coefficients and the shifted low equations have exactly the same normalization at both values. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Semilinear StagesB MF25.BGenericSquare Residual
variable {K : Type} [Field K] [CharZero K] {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

def sample (y : K[X]) (w : RowInput K) (j : K) := principal (bare y (atU w j))

structure Samples (v : Valuation K Γ) (y : K[X]) (w : RowInput K) (j : K) (a b : Γ) : Prop where
  r0 : v (rowU y w j 0-Paired.h0 (sample y w j))<a*b
  r1 : v (rowU y w j 1-Paired.h1 (sample y w j))<a
  r2 : v (rowU y w j 2-Paired.h2 (sample y w j))<b
  r3 : v (rowU y w j 3-Paired.h3 (sample y w j))<a*b
  r4 : v (rowU y w j 4-Paired.h4 (sample y w j))<a*b
  r5 : v (rowU y w j 5-Paired.h5 (sample y w j))<a
  r6 : v (rowU y w j 6-Paired.h6 (sample y w j))<b
  r7 : v (rowU y w j 7-Paired.h7 (sample y w j))<a*b
  r8 : v (rowU y w j 8-Paired.h8 (sample y w j))<a
  r9 : v (rowU y w j 9-Paired.h9 (sample y w j))<b
  r10 : v (rowU y w j 10-Paired.h10 (sample y w j))<a*b

variable {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}

omit [CharZero K] in
theorem basis_at (z : Basis A y w ρ a b) (j : K) : Basis A y (atU w j) ρ a b :=
  ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩

variable [Algebra PencilField K]

theorem samples (hc : CenteredAtZero A.valuation) (z : Basis A y w ρ a b)
    (m : Model A.valuation y w) (hd : w.d=1)
    (hx : A.valuation w.x≤1) (ht : A.valuation w.t≤1) (h0 : A.valuation w.c≤1)
    (j : K) (hj : A.valuation j≤1) :
    Samples A.valuation y w j (A.valuation a) (A.valuation b) := by
  obtain ⟨d,o,s⟩ := choose_amplitudes A y ρ a b
  obtain ⟨dn,on'⟩ := z.positive s
  have e := estimates hc (basis_at z j) ⟨hx,ht,hj,h0⟩ s
  have adjust (i : Fin 11) : exactRow (packed y (atU w j) d o) i=rowU y w j i.val := by
    rw [exactRow,unpack_labels _ _ _ _ dn on' m.center,unpack_data _ _ _ _ dn on' (show (atU w j).d=1 from hd),
      unpack _ _ _ _ dn on']
    rfl
  constructor
  · have q := e.e0
    rw [gap,adjust,read0,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e1
    rw [gap,adjust,read1,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e2
    rw [gap,adjust,read2,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e3
    rw [gap,adjust,read3,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e4
    rw [gap,adjust,read4,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e5
    rw [gap,adjust,read5,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e6
    rw [gap,adjust,read6,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e7
    rw [gap,adjust,read7,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e8
    rw [gap,adjust,read8,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e9
    rw [gap,adjust,read9,unpack _ _ _ _ dn on'] at q
    exact q
  · have q := e.e10
    rw [gap,adjust,read10,unpack _ _ _ _ dn on'] at q
    exact q

#print axioms basis_at
#print axioms samples
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
