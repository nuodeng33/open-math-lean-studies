import FirstPeakThinUnitMixed
import FirstPeakThinWindow
import FirstPoleWideProduct

/-! Six scalar equations for a sixth unit. The seventh and eleventh residuals retain the original exact coefficients. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source Tenth.Rescaled
namespace Thin
set_option maxHeartbeats 12000000
set_option maxRecDepth 62000
open Dilation
namespace UnitPhase
open Tenth Support Quartic
variable {K : Type} [Field K]

structure Relations (x r z q g k l p j n h b3 b5 b6 b7 b11 : K) : Prop where
  e6 : k=3*x+2*q-z*b6
  e5 : l=3*r+2*q*g-z*b5
  e3 : h=4*x*r+q*(2*j-p)-z*b3
  e7 : 0=k*g+l-j+p+q*n-2*x*g-2*r+z*b7
  e11 : 0=z*b11-q*p+2*x*r
  hu : p*j=h*n

variable {T V W L P O : K[X]} {A : ValuationSubring K} {o z x r : K}

theorem seventh_bound (i : Integral A.valuation (A.valuation o) T V W L P O)
    (ho : A.valuation o≤1) (hz : A.valuation z≤1) (hx : A.valuation x≤1)
    (hr : A.valuation r≤A.valuation o) :
    A.valuation (rem7 T V W P O z x r)≤A.valuation o := by
  let v := A.valuation
  let g := parityGrade v (v o)
  have one : v 1≤1 := (map_one v).le
  have zero : v 0≤1 := by rw [map_zero];exact zero_le
  have b : g.Good (Wide.lin T V W P 1 x r) := by
    have eq : Wide.lin T V W P 1 x r=Wide.lower T V W L P O 0 1 x r+O-
        Wide.lower T V W L P O 1 1 x r := by
      simp only [Wide.lower,map_zero,map_one,zero_mul,one_mul,
        zero_pow (by decide : 2≠0),one_pow]
      ring
    rw [eq]
    exact g.good_sub (g.good_add (i.wide ho zero one hx hr).1 i.o) (i.wide ho one one hx hr).1
  have mul {a b : K} (l : v a≤1) (e : v b≤v o) : v (a*b)≤v o := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le l).trans e
  have low : v (e7 T V W P O z x r)≤v o :=
    v.map_sub_le (mul hz ((i.o 7).2 (by decide))) ((b 7).2 (by decide))
  obtain ⟨s,t,u⟩ := i.upper_errors ho hz hx hr
  have p : v (V.coeff 4-V.coeff 6^2)≤1 := by
    rw [sq]
    exact v.map_sub_le (i.v0 4).1 (Six.times_bounded _ (i.v0 6).1 (i.v0 6).1)
  rw [rem7,mul_comm (V.coeff 5)]
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le low (mul t ((i.v0 5).2 (by decide))))
    (mul (i.v0 6).1 u)) (mul p s)

variable [CharZero K] {Y : K[X]} {w : RowInput K}

theorem actual_edges (hy : Centered Y 32) (w : RowInput K) :
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    V.coeff 6-2*W.coeff 2=3*Y.coeff 30-8*w.a ∧
    V.coeff 5-2*W.coeff 1=3*Y.coeff 29-8*w.b := by
  intro T V W
  let Q := Y/ₘT
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hQ : Centered Q 20 := div_centered hy ok.cent (by decide) (by decide)
  have hv : Centered V 8 := v_top hy ok.cent
  have q := finite_centered_div_offset23 hy ok.cent (by decide) (by decide)
  have v := finite_centered_div_offset23 hQ ok.cent (by decide) (by decide)
  have u := finite_centered_div_offset23 ok.cent hv (by decide) (by decide)
  change Q.coeff 18=Y.coeff 30-T.coeff 10 ∧ Q.coeff 17=Y.coeff 29-T.coeff 9 at q
  change V.coeff 6=Q.coeff 18-T.coeff 10 ∧ V.coeff 5=Q.coeff 17-T.coeff 9 at v
  change W.coeff 2=T.coeff 10-V.coeff 6 ∧ W.coeff 1=T.coeff 9-V.coeff 5 at u
  constructor
  · rw [u.1,v.1,q.1,ok.a]
    ring
  rw [u.2,v.2,q.2,ok.b]
  ring

omit [CharZero K] in
theorem low_rows {d : Division K} {q : K} (g : Rescaled.Good d) (f : d.F=1)
    (eq : assemble d z 1 q=0) :
    d.A-2*d.k=3*d.s+2*q-z*beta d z q 6 ∧
    d.B-2*d.l=3*d.r+2*q*d.G-z*beta d z q 5 ∧
    d.H=4*d.s*d.r+q*(2*d.J-d.P)-z*mix d z q := by
  have s : Thin.six d z q=0 := clear_zero eq _ 6 (congrFun eq 5)
  have r : Thin.five d z q=0 := clear_zero eq _ 5 (congrFun eq 6)
  have t : clear d z q ((2*d.k*d.l-d.V.coeff 3)+3*(d.s*d.l+d.r*d.k)+4*d.s*d.r) 3=0 :=
    clear_zero eq _ 3 (congrFun eq 7)
  have p : d.H=d.V.coeff 3-d.A*d.l-d.B*d.k+2*d.k*d.l := rfl
  simp only [six,five,clear,g.hf,g.hg,f,ite_eq_right (by decide : (5:ℕ)≠3),
    ite_eq_right (by decide : (6:ℕ)≠3),ite_true] at s r t
  simp only [p,Division.J,f,mix,beta]
  refine ⟨by linear_combination s,by linear_combination r,?_⟩
  linear_combination t-d.k*r-d.l*s

structure Base (A : ValuationSubring K) (Y : K[X]) (w : RowInput K) (o : K) : Prop where
  model : Model A.valuation Y w
  unit : w.f=1
  nz : o≠0
  size : A.valuation o≤1
  tn : w.t≠0
  sn : w.s≠0
  z : A.valuation w.t⁻¹<1
  x : A.valuation (w.t⁻¹*w.s)<1
  q : A.valuation ((w.t⁻¹)^2*w.c)<1
  r : A.valuation (w.t⁻¹*w.r)<A.valuation o
  p : A.valuation (entry Y w)<A.valuation o
  scale : A.valuation o=max (A.valuation (Y.coeff 29)) (A.valuation w.g)
  product : reads A (2*((w.t⁻¹)^2*w.c)*w.s) 1
  ninth : A.valuation (2*((w.t⁻¹)^2*w.c)*w.r-w.g)<A.valuation o
  graded :
    let T := sectionT Y w
    Integral A.valuation (A.valuation o)
      T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT)

variable [Algebra PencilField K] in
theorem base_of (hc : CenteredAtZero A.valuation) (h : Narrow A Y w o) : Base A Y w o :=
  ⟨h.model,h.unit,h.active.nz,h.active.small.le,h.tn,h.sn,h.z,h.x,h.q,h.r,h.p,h.scale,
   h.product,ninth_error hc h,graded h.active h.model hc⟩

theorem equations (h : Base A Y w o) :
    let T := sectionT Y w
    let z := w.t⁻¹
    let x := z*w.s
    let r := z*w.r
    let q := z^2*w.c
    let d := Thin.input Y w z
    ∃ b7 b11, A.valuation b7≤A.valuation o ∧
      reads A ((b11-d.N)/o) 0 ∧
      Relations x r z q w.g (3*Y.coeff 30-8*w.a) (3*Y.coeff 29-8*w.b)
        (entry Y w) (Constant.J Y w) d.N (hOf Y T)
        (mix d z q) (beta d z q 5) (beta d z q 6) b7 b11 := by
  intro T z x r q d
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  let v := A.valuation
  let b7 := rem7 T V W P O z x r
  let b11 := e11 V W P O z x
  let m := h.model
  have ok : SectionOK Y w T := sectionT_ok m.center w
  have gr : Integral v (v o) T V W L P O := h.graded
  have vt := v.pos_iff.mpr h.nz
  have sec : d.T=T := original_prefix m.center w _ _ _ _
  have nd : d.N=V.coeff 4*P.coeff 11-P.coeff 7 := by
    rw [Division.N,Division.V,sec];rfl
  have sm : v (b11-d.N)<v o := by
    rw [nd,show b11-(V.coeff 4*P.coeff 11-P.coeff 7)=
      z*O.coeff 11+x*P.coeff 11*W.coeff 2 by unfold b11 e11;ring]
    have small {a b : K} (sa : v a<1) (ub : v b≤v o) : v (a*b)<v o := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left ub zero_le).trans_lt
        ((mul_lt_mul_of_pos_right sa vt).trans_eq (one_mul _))
    exact v.map_add_lt (small h.z ((gr.o 11).2 (by decide)))
      (by rw [mul_right_comm];exact small (Six.small_times _ h.x (gr.w 2).1) h.p.le)
  refine ⟨b7,b11,seventh_bound gr h.size h.z.le h.x.le h.r.le,
    reads.of_lt (by rw [map_div₀,div_lt_one₀ vt];exact sm),?_⟩
  have eq : assemble d z 1 q=0 := Rescaled.actual m (inv_mul_cancel₀ h.tn) (one_mul _).symm
  have gd : Rescaled.Good d := sound m.center _ _
  obtain ⟨a,b,c⟩ := low_rows gd h.unit eq
  have ab : d.A-2*d.k=3*Y.coeff 30-8*w.a ∧ d.B-2*d.l=3*Y.coeff 29-8*w.b := by
    rw [Division.A,Division.k,Division.B,Division.l,Division.W,Division.V,sec]
    exact actual_edges m.center w
  rw [ab.1] at a
  rw [ab.2] at b
  have j : d.J=Constant.J Y w := by rw [Division.J,Division.L,Division.k,Division.l,Division.W,sec];rfl
  have u : d.H=hOf Y T := by rw [Division.H,sec];rfl
  rw [j,u] at c
  have e : z*w.t=1 := inv_mul_cancel₀ h.tn
  have d7 : cut V 7 (main T V W L P O w.t w.c w.s w.r)=0 := by
    rw [m.main_value]
    exact m.projected _ (by decide)
  have lh : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound m.center ok.cent))
      ok.L7 (by decide)
  have h7 := (top m).row_seven (modByMonic_add_div _ _).symm
    (v_top m.center ok.cent) (w_top m.center ok.cent) lh e d7
  change 0=(V.coeff 6-W.coeff 2)*L.coeff 5+(V.coeff 5-W.coeff 1)*L.coeff 6-
        L.coeff 3+P.coeff 11+q*(V.coeff 4*P.coeff 11-P.coeff 7)-
        2*x*L.coeff 5-2*r*L.coeff 6+z*b7 at h7
  rw [ok.L5,ok.L6,h.unit] at h7
  have j0 : Constant.J Y w=L.coeff 3-W.coeff 2*w.g-W.coeff 1*w.f := rfl
  have x0 : d.N=w.x*Constant.J Y w := by
    rw [←j]
    unfold d Thin.input
    rw [trial,original_prefix m.center]
    exact (sub_eq_zero.mp ((Constant.seventh_identity m.center w).symm.trans (congrFun m.solve 0))).symm
  refine ⟨a,b,c,?_,((top m).normalized e).1,?_⟩
  · rw [nd,j0,h.unit,←(actual_edges m.center w).1,←(actual_edges m.center w).2]
    change 0=(V.coeff 6-2*W.coeff 2)*w.g+(V.coeff 5-2*W.coeff 1)-
      (L.coeff 3-W.coeff 2*w.g-W.coeff 1*1)+P.coeff 11+
        q*(V.coeff 4*P.coeff 11-P.coeff 7)-2*x*w.g-2*r+z*b7
    linear_combination h7
  rw [x0,show entry Y w=w.x*hOf Y T from ok.P11]
  ring

#print axioms seventh_bound
#print axioms actual_edges
#print axioms low_rows
#print axioms base_of
#print axioms equations
end UnitPhase
end Thin
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
