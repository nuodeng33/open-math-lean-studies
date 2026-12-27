import FirstPeakFifthScaledHigh
import FirstPeakFifthScale
import FirstPeakFifthForms

/-! Nonzero evaluation of the sixth weight even label. At a retained prime, its scale and the displacement scale cannot both attain equality. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open FiniteLayer
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {Y : K[X]} {w : RowInput K} {ρ u m : K}

omit [CharZero K] in
theorem nonzero_label (hc : CenteredAtZero A.valuation) :
    linearLabel (red A (constants K 30)) (red A (constants K 28)) (red A (constants K 26))≠0 := by
  let y := fun i => red A (constants K i)
  let p : MvPolynomial (Fin 31) ℚ := 128*MvPolynomial.X 26-112*MvPolynomial.X 28*MvPolynomial.X 30+
    35*MvPolynomial.X 30^3
  have nz : p≠0 := by
    intro e
    have h := congrArg (MvPolynomial.aeval (fun i : Fin 31 => if i=26 then (1:ℚ) else 0)) e
    norm_num [p] at h
  have inj : Function.Injective
      (MvPolynomial.aeval y : MvPolynomial (Fin 31) ℚ →ₐ[ℚ] ResidueField A) := residual_labels hc
  apply div_ne_zero _ (by norm_num)
  have h := (map_ne_zero_iff _ inj).mpr nz
  simp only [p,map_mul,map_sub,map_add,map_pow,map_ofNat,MvPolynomial.aeval_X] at h
  exact h

omit [CharZero K] [Algebra PencilField K] [CharZero (ResidueField A)] in
theorem read_pow {x : K} {a : ResidueField A} (r : reads A x a) (n : ℕ) :
    reads A (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact ⟨(map_one _).le,red_one _⟩
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul r

namespace Context
variable (h : Context A Y w ρ u m)
include h

theorem label_eq :
    Calc.labelPart (red A ∘ Calc.vector Y w u)=
      red A (ρ/u)^6*linearLabel (red A (constants K 30)) (red A (constants K 28))
        (red A (constants K 26)) := by
  have eq (i : Fin 31) (a : i.val%2=0) :
      red A (Y.coeff i.val/u^(32-i.val))=red A (ρ/u)^(32-i.val)*red A (constants K i) := by
    have w : A.valuation (ρ/u)≤1 := by
      rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr h.un)];exact h.target
    have t := ((read_pow (reads.of_le w) (32-i.val)).mul
      (reads.of_le (FiniteLayer.unit_coeff h.hc i).le)).2
    rw [h.labels,target,StagesB.scale,dst₁,a,pow_zero,mul_one,
      show ρ^(32-i.val)*constants K i/u^(32-i.val)=(ρ/u)^(32-i.val)*constants K i by
        rw [div_pow];ring]
    exact t
  change linearLabel (red A (Y.coeff 30/u^2)) (red A (Y.coeff 28/u^4))
      (red A (Y.coeff 26/u^6))=_
  have a : red A (Y.coeff 30/u^2)=red A (ρ/u)^2*red A (constants K 30) := eq 30 (by decide)
  have b : red A (Y.coeff 28/u^4)=red A (ρ/u)^4*red A (constants K 28) := eq 28 (by decide)
  have c : red A (Y.coeff 26/u^6)=red A (ρ/u)^6*red A (constants K 26) := eq 26 (by decide)
  rw [a,b,c,linearLabel,linearLabel]
  ring

theorem active (dm : A.valuation m=max (A.valuation (w.t⁻¹*w.r)) (A.valuation ((w.t⁻¹)^2*w.c))) :
    let f := red A (w.f/u^6)
    let r := Calc.labelPart (red A ∘ Calc.vector Y w u)
    let t := red A (m/u^3)^2
    r*t=0 ∧ (f≠0 ∨ r≠0 ∨ t≠0) := by
  let v := A.valuation
  have pm := v.pos_iff.mpr h.un
  have a : v (ρ/u)≤1 := by rw [map_div₀,div_le_one₀ pm];exact h.target
  have eq1 : red A (ρ/u)≠0 ↔ v ρ=v u := by
    rw [ne_eq,red_vanish a,map_div₀,div_lt_one₀ pm]
    exact ⟨h.target.eq_of_not_lt,fun e => e.ge.not_gt⟩
  have eq2 : red A (m/u^3)≠0 ↔ v m=v u^3 := by
    rw [ne_eq,red_vanish h.bounds.2.2.1,map_div₀,
      div_lt_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow]
    exact ⟨h.small.eq_of_not_lt,fun e => e.ge.not_gt⟩
  have eq3 : red A (w.f/u^6)≠0 ↔ v w.f=v u^6 := by
    rw [ne_eq,red_vanish (show v (w.f/u^6)≤1 from h.truncate.ok 6),map_div₀,
      div_lt_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.un)),map_pow]
    exact ⟨h.sixth.eq_of_not_lt,fun e => e.ge.not_gt⟩
  dsimp only
  rw [h.label_eq]
  constructor
  · by_cases r : red A (ρ/u)=0
    · rw [r,zero_pow (by decide : (6:ℕ)≠0),zero_mul,zero_mul]
    by_cases t : red A (m/u^3)=0
    · rw [t,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
    exact False.elim ((separate_square h.sep).1 (by rw [←dm,eq2.mp t,eq1.mp r,←pow_mul]))
  rcases h.high with x|x|x
  · exact Or.inr (Or.inl (mul_ne_zero (pow_ne_zero _ (eq1.mpr x)) (nonzero_label h.hc)))
  · exact Or.inl (eq3.mpr x)
  exact Or.inr (Or.inr (pow_ne_zero _ (eq2.mpr x)))

#print axioms nonzero_label
#print axioms read_pow
#print axioms label_eq
#print axioms active
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Read the ten exact normalized equations directly from the monic sections, before applying the bounds on coefficients and ratios. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Thin.UnitPhase Tenth.Rescaled Quartic
variable {K : Type} [Field K] [CharZero K]

structure Exact (f s r z x d q k l p h j n o k0 O₁ O₃ O₄ O₅ O₆ O₇ : K) : Prop where
  r10 : 2*q*s=f-d^2-z*O₁+k0*x^2
  r6 : k=3*x+2*q*f-z*O₆
  r5 : l=3*d+2*q-z*O₅
  r3 : h=4*x*d+q*(2*j-p)-z*O₃
  r7 : j-p=k+l*f-2*x-2*d*f+q*n+z*O₇
  r11 : q*p=2*x*d+z*n+z^2*O₄+z*x*p*k0
  rx : x=z*s
  rd : d=z*r
  hp : p=o*h
  hn : n=o*j

omit [CharZero K] in
theorem projections {D : Division K} {z q : K} (g : Tenth.Rescaled.Good D) (f : D.G=1)
    (eq : assemble D z 1 q=0) :
    D.A-2*D.k=3*D.s+2*q*D.F-z*beta D z q 6 ∧
    D.B-2*D.l=3*D.r+2*q-z*beta D z q 5 ∧
    D.H=4*D.s*D.r+q*(2*D.J-D.P)-z*mix D z q := by
  have s : Thin.six D z q=0 := Thin.clear_zero eq _ 6 (congrFun eq 5)
  have r : Thin.five D z q=0 := Thin.clear_zero eq _ 5 (congrFun eq 6)
  have t : Thin.clear D z q ((2*D.k*D.l-D.V.coeff 3)+3*(D.s*D.l+D.r*D.k)+4*D.s*D.r) 3=0 :=
    Thin.clear_zero eq _ 3 (congrFun eq 7)
  have p : D.H=D.V.coeff 3-D.A*D.l-D.B*D.k+2*D.k*D.l := rfl
  simp only [Thin.six,Thin.five,Thin.clear,g.hf,g.hg,f,ite_eq_right (by decide : (5:ℕ)≠3),
    ite_eq_right (by decide : (6:ℕ)≠3),ite_true] at s r t
  simp only [p,Division.J,f,mix,beta]
  refine ⟨by linear_combination s,by linear_combination r,?_⟩
  linear_combination t-D.k*r-D.l*s

variable [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {ρ u m : K}
namespace Context
variable (h : Context A Y w ρ u m)
include h
theorem equations :
    let T := sectionT Y w
    let z := w.t⁻¹
    let q := z^2*w.c
    let D := Thin.input Y w z
    let O := Calc.observations D z q
    Exact w.f w.s w.r z (z*w.s) (z*w.r) q
      (3*Y.coeff 30-8*w.a) (3*Y.coeff 29-8*w.b) (entry Y w)
      (hOf Y T) (Constant.J Y w) D.N w.x (D.W.coeff 2)
      (O 0) (O 5) (O 1) (O 2) (O 3) (O 4) := by
  intro T z q D O
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let U := Y%ₘT
  let b := h.model
  let x := z*w.s
  let d := z*w.r
  have ok : SectionOK Y w T := sectionT_ok b.center w
  have sec : D.T=T := original_prefix b.center w _ _ _ _
  have nd : D.N=V.coeff 4*P.coeff 11-P.coeff 7 := by
    rw [Division.N,Division.V,sec];rfl
  have e : z*w.t=1 := inv_mul_cancel₀ h.inv
  have h10 : O 0=e10 T V W P U z x d := by
    change Calc.u10 D z=_
    rw [Calc.u10,Division.V,Division.W,sec];rfl
  have h11 : O 1=U.coeff 11 := by change (D.Y%ₘD.T).coeff 11=_;rw [sec];rfl
  have h7 : O 4=rem7 T V W P U z x d := by
    change Calc.u7 D z=_
    rw [Calc.u7,Calc.u10,Calc.u9,Calc.u11,Division.V,Division.W,sec,rem7,sq]
    rfl
  have eq : assemble D z 1 q=0 := Tenth.Rescaled.actual b e (one_mul _).symm
  have gd : Tenth.Rescaled.Good D := sound b.center _ _
  obtain ⟨i,j,k⟩ := projections gd h.ng eq
  have ab : D.A-2*D.k=3*Y.coeff 30-8*w.a ∧ D.B-2*D.l=3*Y.coeff 29-8*w.b := by
    rw [Division.A,Division.k,Division.B,Division.l,Division.W,Division.V,sec]
    exact actual_edges b.center w
  rw [ab.1] at i
  rw [ab.2] at j
  have jj : D.J=Constant.J Y w := by rw [Division.J,Division.L,Division.k,Division.l,Division.W,sec];rfl
  have hh : D.H=hOf Y T := by rw [Division.H,sec];rfl
  have ww : D.W=W := by rw [Division.W,sec];rfl
  rw [jj,hh] at k
  have d7 : cut V 7 (main T V W L P U w.t w.c w.s w.r)=0 := by
    rw [b.main_value]
    exact b.projected _ (by decide)
  have lh : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound b.center ok.cent))
      ok.L7 (by decide)
  have a7 := (Tenth.top b).row_seven (modByMonic_add_div _ _).symm
    (v_top b.center ok.cent) (w_top b.center ok.cent) lh e d7
  change 0=(V.coeff 6-W.coeff 2)*L.coeff 5+(V.coeff 5-W.coeff 1)*L.coeff 6-
        L.coeff 3+P.coeff 11+q*(V.coeff 4*P.coeff 11-P.coeff 7)-
        2*x*L.coeff 5-2*d*L.coeff 6+z*rem7 T V W P U z x d at a7
  have l5 : L.coeff 5=w.g := ok.L5
  have l6 : L.coeff 6=w.f := ok.L6
  rw [l5,l6,h.ng] at a7
  have j0 : Constant.J Y w=L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f := rfl
  have x0 : D.N=w.x*Constant.J Y w := by
    rw [←jj]
    unfold D Thin.input
    rw [trial,original_prefix b.center]
    exact (sub_eq_zero.mp ((Constant.seventh_identity b.center w).symm.trans (congrFun b.solve 0))).symm
  obtain ⟨a11,a10,_⟩ := (Tenth.top b).normalized e
  change 0=z*e11 V W P U z x-q*P.coeff 11+2*x*d at a11
  change 0=z*e10 T V W P U z x d-L.coeff 6+2*q*w.s+d^2-W.coeff 2*x^2 at a10
  rw [e11] at a11
  rw [l6] at a10
  refine ⟨?_,i,j,k,?_,?_,rfl,rfl,ok.P11,x0⟩
  · rw [h10,ww]
    change 2*q*w.s=w.f-d^2-z*e10 T V W P U z x d+W.coeff 2*x^2
    linear_combination -a10
  · rw [h7,nd,j0,h.ng,←(actual_edges b.center w).1,←(actual_edges b.center w).2]
    change L.coeff 3-W.coeff 2*1-W.coeff 1*w.f-P.coeff 11=
      V.coeff 6-2*W.coeff 2+(V.coeff 5-2*W.coeff 1)*w.f-2*x-2*d*w.f+
        q*(V.coeff 4*P.coeff 11-P.coeff 7)+z*rem7 T V W P U z x d
    linear_combination a7
  rw [nd,h11,ww]
  change q*P.coeff 11=2*x*d+z*(V.coeff 4*P.coeff 11-P.coeff 7)+z^2*U.coeff 11+
    z*x*P.coeff 11*W.coeff 2
  linear_combination a11

#print axioms projections
#print axioms equations
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
