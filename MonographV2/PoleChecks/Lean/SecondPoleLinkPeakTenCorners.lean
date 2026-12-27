import SecondPoleLinkPeakShiftMagnitude
import SecondPoleLinkPeakPolarWitness
import FirstPeakWide
import FirstPeakTenthQuarticFrame
import FirstPeakTenthVertical
import SecondPoleLinkPeakTenTransport
import FirstPeakTenthQuarticExclude
import FirstPeakTenthVerticalEliminate

/- Ring versions of the two polynomial identities in FirstPeakWide and
FirstPeakCubeSlots. In particular the coefficient ring can have nilpotents. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
open MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

open MultiplicationBudget.BReflection.GeometricMass.Peak.Wide
variable {K : Type} [CommRing K]

theorem decomposition (T V W L P O : K[X]) (t s r : K) :
    main T V W L P O t 0 s r=lower T V W L P O 1 t s r-cube W t s r := by
  simp only [main,small,dFactor,lower,quad,lin,cube,Q,J,E,B,map_mul,map_sub,
    map_neg,map_pow,map_zero,map_one,map_ofNat]
  ring

theorem dilation (T V W L P O : K[X]) (z t s r : K) :
    C (z^3)*main T V W L P O t 0 s r=
    C z*lower T V W L P O z (z*t) (z*s) (z*r)-cube W (z*t) (z*s) (z*r) := by
  rw [decomposition]
  simp only [lower,quad,lin,cube,Q,J,E,B,map_mul,map_pow,map_neg,map_sub,map_one,map_ofNat]
  ring


theorem square_slots {W : K[X]} (hw : Centered W 4) :
    (W*W).coeff 8=1 ∧ (W*W).coeff 7=0 ∧ (W*W).coeff 6=2*W.coeff 2 ∧
    (W*W).coeff 5=2*W.coeff 1 ∧ (W*W).coeff 3=2*W.coeff 2*W.coeff 1 := by
  have c (i : ℕ) (hi : i≤8) := coeff_window hw.degree.le hw.degree.le i hi
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  rw [c 8 (by decide),c 7 (by decide),c 6 (by decide),c 5 (by decide),c 3 (by decide)]
  norm_num [divWindow,hw.top,w3]
  repeat' apply And.intro
  all_goals ring

theorem cube_slots {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4) (t s r : K) :
    let p := cube W t s r
    let k := W.coeff 2
    let l := W.coeff 1
    sweep V 7 p=0 ∧
    sweep V 6 p=t^2*(3*s-t*(V.coeff 6-2*k)) ∧
    sweep V 5 p=t^2*(3*r-t*(V.coeff 5-2*l)) ∧
    sweep V 3 p=t^3*(2*k*l-V.coeff 3)+3*t^2*(s*l+r*k)+4*t*s*r := by
  obtain ⟨a,b,c,d,e⟩ := square_slots hw
  have w3 : W.coeff 3=0 := hw.prev (by decide)
  have v7 : V.coeff 7=0 := hv.prev (by decide)
  have w5 : W.coeff 5=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have w6 : W.coeff 6=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have w7 : W.coeff 7=0 := coeff_eq_zero_above hw.degree.le (by decide)
  have b0 : (B s r).natDegree≤2 := by unfold B;compute_degree!
  have e0 : (E W t s r).natDegree≤4 :=
    bound_add_same ((natDegree_C_mul_le ..).trans hw.degree.le) (b0.trans (by decide))
  have e3 : (E W t s r).coeff 3=0 := by
    rw [E,coeff_add,coeff_C_mul,w3,coeff_eq_zero_above b0 (by decide)]
    ring
  have bb : B s r*B s r=C (s^2)*X^4+C (2*s*r)*X^3+C (r^2)*X^2 := by
    simp only [B,map_pow,map_mul,map_ofNat]
    ring
  have wb : W*B s r=C s*(X^2*W)+C r*(X^1*W) := by unfold B;ring
  dsimp only
  simp only [sweep,cube,wb,bb,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X_pow_mul',
    a,b,c,d,e,e3,coeff_eq_zero_above e0 (by decide : 4<5),
    coeff_eq_zero_above e0 (by decide : 4<6),coeff_eq_zero_above e0 (by decide : 4<7),
    coeff_eq_zero_above e0 (by decide : 4<8)]
  norm_num [w3,w5,w6,w7,hw.top,v7]
  repeat' apply And.intro
  all_goals ring


theorem vanish_cube {V W : K[X]} (hv : Centered V 8) (hw : Centered W 4)
    (s r : K) (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) : sweep V i (Wide.cube W 1 s r)=0 := by
  by_cases j : i=7
  · subst i;exact (cube_slots hv hw 1 s r).1
  have u : 8 < i := by omega
  have d : (Wide.B s r).natDegree≤2 := by unfold Wide.B;compute_degree!
  have t : (Wide.cube W 1 s r).natDegree≤8 := by
    unfold Wide.cube Wide.E
    have e := hw.degree.le
    compute_degree!
  rw [sweep,coeff_eq_zero_above t u,coeff_eq_zero_above hv.degree.le u,mul_zero,sub_zero]


#print axioms decomposition
#print axioms dilation
#print axioms square_slots
#print axioms cube_slots
#print axioms vanish_cube
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite


/- The two rescalings are performed in a commutative algebra. The
only required multiplier is a specified inverse of t or c. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
open MultiplicationBudget.BReflection.GeometricMass.Peak
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 28000

variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    {Y : K[X]} {w : RowInput K} {z a b l k e : K}

def tenEntry (Y : K[X]) (w : RowInput K) := (pOf Y (sectionT Y w)).coeff 11
def tenStub (w : RowInput K) (t c s r : K) : RowInput K :=
  ⟨w.a,w.b,w.d,w.f,w.g,0,t,0,c,s,r⟩

theorem ten_prefix (hy : Centered Y 32) (w : RowInput K) (t c s r : K) :
    prefixT Y (tenStub w t c s r) (tenEntry Y w)=sectionT Y w := by
  rw [tenEntry,(sectionT_ok hy w).P11,section_h hy]
  exact recovers_section Y w

theorem ten_seventh (hy : Centered Y 32) (h : rows Y w=0) :
    let d := PolarLayer.point Y w
    w.x*d.J=d.N := by
  change w.x*(peakDivision Y w).J=(secV Y w).coeff 4*tenEntry Y w-
    (pOf Y (sectionT Y w)).coeff 7
  rw [tenEntry,←peak_forced_entry hy]
  exact (peak_seventh hy h).symm

section
open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Rescaled
  (level low nine seven equations assemble)

theorem ten_quartic (hy : Centered Y 32) (h : rows Y w=0) (ht : z*w.t=1) (hb : b=a*(z^2*w.c)) :
    equations Y (tenStub w 0 0 (z*w.s) (z*w.r)) ((tenEntry Y w)) z a b=0 := by
  let d := PolarLayer.point Y w
  let q := input Y (sectionT Y w) (tenStub w 0 0 (z*w.s) (z*w.r)) ((tenEntry Y w))
  let P := pOf Y d.T
  have hv : Centered d.V 8 := v_top hy (section_center _ _)
  have hw : Centered d.W 4 := w_top hy (section_center _ _)
  have base (i : ℕ) :
      z^3*d.projected i=z*level q z i-sweep d.V i (Wide.cube d.W 1 q.s q.r) := by
    have f := dilation d.T d.V d.W d.L P (Y%ₘd.T) z w.t w.s w.r
    have g : main d.T d.V d.W d.L P (Y%ₘd.T) w.t 0 w.s w.r=d.Remainder :=
      main_value hy w 0
    rw [g,ht] at f
    have t := congrArg (sweep d.V i) f
    rw [sweep_scale,sweep_sub,sweep_scale] at t
    exact t
  have high (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
      level q z i=z^2*d.projected i := by
    have t := base i
    rw [vanish_cube hv hw _ _ _ hi,sub_zero] at t
    linear_combination -w.t*t-(level q z i-z^2*d.projected i)*ht
  have n : nine q z=z^2*d.ninth := by
    rw [nine,high 9 (by decide),high 11 (by decide),Division.ninth,show q.A=d.A from rfl]
    ring
  have s : seven q z=z^2*d.seventh := by
    rw [seven,high 7 (by decide),n,high 10 (by decide),high 11 (by decide),Division.seventh,
      show q.A=d.A from rfl,show q.B=d.B from rfl,show q.V=d.V from rfl]
    ring
  have chk (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) (c : K)
      (ec : sweep d.V i (Wide.cube d.W 1 q.s q.r)=c) : low q z a b c i=0 := by
    let v := 2*(q.s*q.V.coeff (i-2)+q.r*q.V.coeff (i-1))-z*P.coeff i-2*q.L.coeff i-
       (2*q.s*q.V.coeff 6-z*P.coeff 8)*q.V.coeff i+(if i=3 then q.P else 0)
    have eq : v=z*(coefficient d i+(if i=3 then w.t*(tenEntry Y w) else 0)) := by
      change 2*(z*w.s*d.V.coeff (i-2)+z*w.r*d.V.coeff (i-1))-z*P.coeff i-2*d.L.coeff i-
        (2*(z*w.s)*d.V.coeff 6-z*P.coeff 8)*d.V.coeff i+(if i=3 then (tenEntry Y w) else 0)=
        z*(2*(w.s*d.V.coeff (i-2)+w.r*d.V.coeff (i-1))-P.coeff i-2*w.t*d.L.coeff i-
        (2*w.s*d.V.coeff 6-P.coeff 8)*d.V.coeff i+(if i=3 then w.t*(tenEntry Y w) else 0))
      split
      · linear_combination (2*d.L.coeff i-(tenEntry Y w))*ht
      linear_combination 2*d.L.coeff i*ht
    have t := base i
    rw [ec] at t
    have y : 0=d.projected i+w.c*(coefficient d i+(if i=3 then w.t*(tenEntry Y w) else 0)) :=
      affine hy h i (by omega)
    change a*(z*level q z i-c)+b*v=0
    rw [←t,hb,eq]
    linear_combination -a*z^3*y
  have u : d.projected 11=w.c*d.P := (upper hy h).1
  have y : d.projected 10= -(2*(w.c*w.s)) := (upper hy h).2.1
  have f : d.ninth= -(2*(w.c*w.r)) := (upper hy h).2.2.1
  have i7 : d.seventh= -(w.c*w.x)*d.J := (upper hy h).2.2.2
  have j : w.x*d.J=d.N := ten_seventh hy h
  obtain ⟨_,m6,m5,m3⟩ := cube_slots hv hw 1 q.s q.r
  simp only [one_pow,one_mul,mul_one] at m6 m5 m3
  rw [equations,trial,ten_prefix hy]
  change assemble q z a b=0
  funext i
  fin_cases i
  · change a*level q z 11-b*q.P=0
    rw [high 11 (by decide),u,hb,show q.P=d.P from rfl];ring
  · change a*z*level q z 10+2*b*q.s=0
    rw [high 10 (by decide),y,hb,show q.s=z*w.s from rfl];ring
  · change a*z*nine q z+2*b*q.r=0
    rw [n,f,hb,show q.r=z*w.r from rfl];ring
  · change a*seven q z+b*q.N=0
    rw [s,i7,hb,show q.N=d.N from rfl,←j];ring
  · change q.s*nine q z-q.r*level q z 10=0
    rw [n,f,high 10 (by decide),y,show q.s=z*w.s from rfl,show q.r=z*w.r from rfl];ring
  · exact chk 6 (by decide) _ m6
  · exact chk 5 (by decide) _ m5
  exact chk 3 (by decide) _ m3
end

section
open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Vertical
  (part finish equations assemble)

theorem ten_vertical (hy : Centered Y 32) (h : rows Y w=0) (nz : z*w.c=1)
    (m : b=a*(w.c*w.x)) (n : k=l*(w.c*w.x)) (t : e=l*(w.c*(w.u-2*w.t))) :
    equations Y w ((tenEntry Y w)) z a b l k e=0 := by
  let d := PolarLayer.point Y w
  have r : trial Y {w with c:=0} ((tenEntry Y w))=d := by
    have p : prefixT Y {w with c:=0} ((tenEntry Y w))=sectionT Y w :=
      ten_prefix hy w 0 0 0 0
    rw [trial,p]
    rfl
  have h11 : d.projected 11=w.c*d.P := (upper hy h).1
  have h7 : d.seventh= -(w.c*w.x)*d.J := (upper hy h).2.2.2
  have key : d.P=w.x*d.H := (sectionT_ok hy w).P11
  have hj : w.x*d.J-d.N=0 := sub_eq_zero.mpr (ten_seventh hy h)
  have middle (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : part d z i=0 := by
    have h0 : 0=d.projected i+w.c*(coefficient d i+(if i=3 then d.t*d.P else 0)) :=
      affine hy h i (by omega)
    rw [part]
    linear_combination -z*h0-(coefficient d i+(if i=3 then d.t*d.P else 0))*nz
  have last (i : ℕ) (hi : i=6 ∨ i=5 ∨ i=3) : finish d w l k e i=0 := by
    have q : 0=PolarLayer.offset d i+w.c*w.x*PolarLayer.drift d w i+
      w.c*(w.u-2*w.t)*d.L.coeff i+d.projected 11*(if i=3 then d.t-w.u else 0) :=
      equation hy h i hi
    rw [finish,n,t]
    by_cases h3 : i=3
    · rw [ite_eq_left h3,ite_eq_left h3,h11] 
      rw [ite_eq_left h3,h11] at q
      have et : d.t=w.t := rfl
      rw [et] at q ⊢
      linear_combination -l*q
    rw [ite_eq_right h3,ite_eq_right h3]
    rw [ite_eq_right h3] at q
    linear_combination -l*q
  rw [equations,r]
  funext i
  fin_cases i
  · change z*d.seventh+d.N=0
    rw [h7]
    linear_combination -w.x*d.J*nz-hj
  · exact middle 6 (by decide)
  · exact middle 5 (by decide)
  · exact middle 3 (by decide)
  · change a*d.projected 11-b*d.H=0
    rw [h11,key,m];ring
  · change a*d.seventh+b*d.J=0
    rw [h7,m];ring
  · exact last 6 (by decide)
  · exact last 5 (by decide)
  exact last 3 (by decide)
end

#print axioms tenEntry
#print axioms tenStub
#print axioms ten_prefix
#print axioms ten_seventh
#print axioms ten_quartic
#print axioms ten_vertical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.PolarFinite


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}

section
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

def tenQuartic (y : Fin 31→R) (w : RowInput R) (p z a b : R) :=
  Tenth.Rescaled.family (peakPrim ∘ y) (peakFwd peakPrim w) (peakPrim p)
    (peakPrim z) (peakPrim a) (peakPrim b) (peakBi 1)

def tenVertical (y : Fin 31→R) (w : RowInput R) (p z a b l k e : R) :=
  Tenth.Vertical.family (peakPrim ∘ y) (peakFwd peakPrim w) (peakPrim p)
    (peakPrim z) (peakPrim a) (peakPrim b) (peakPrim l) (peakPrim k) (peakPrim e) (peakBi 1)

theorem ten_quartic_map [Nontrivial R] (f : R→+*S) (y : Fin 31→R) (w : RowInput R)
    (p z a b : R) :
    tenMap f ∘ tenQuartic y w p z a b=tenQuartic (f ∘ y) (peakFwd f w)
      (f p) (f z) (f a) (f b) := by
  have h := Tenth.Rescaled.family_map (tenMap f) (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim p) (peakPrim z) (peakPrim a) (peakPrim b) (peakBi 1)
  rw [ten_labels_map,ten_slots_map,ten_unit,ten_prim,ten_prim,ten_prim,ten_prim] at h
  exact h

theorem ten_vertical_map [Nontrivial R] (f : R→+*S) (y : Fin 31→R) (w : RowInput R)
    (p z a b l k e : R) :
    tenMap f ∘ tenVertical y w p z a b l k e=tenVertical (f ∘ y) (peakFwd f w)
      (f p) (f z) (f a) (f b) (f l) (f k) (f e) := by
  have h := Tenth.Vertical.family_map (tenMap f) (peakPrim ∘ y) (peakFwd peakPrim w)
    (peakPrim p) (peakPrim z) (peakPrim a) (peakPrim b) (peakPrim l)
    (peakPrim k) (peakPrim e) (peakBi 1)
  simp only [ten_labels_map,ten_slots_map,ten_unit,ten_prim] at h
  exact h

end

def tenQuarticInput (w : RowInput (DualNumber K)) (z : K) : RowInput K :=
  ⟨w.a.fst,w.b.snd,w.d.fst,w.f.fst,w.g.snd,0,0,0,0,z*w.s.fst,z*w.r.snd⟩

open PolarFinite (tenEntry tenStub)
omit [CharZero K] in
theorem ten_twist (w : RowInput (DualNumber K)) (hw : colors w) :
    Tenth.twist (peakFwd peakPrim (tenFull w)) (peakBi 1)=w := by
  obtain ⟨a,b,d,f,g,x,t,u,c,s,r⟩ := hw
  apply rowInput_ext
  · exact peak_read_even _ a
  · exact ten_odd _ b
  · exact peak_read_even _ d
  · exact peak_read_even _ f
  · exact ten_odd _ g
  · exact peak_read_even _ x
  · exact peak_read_even _ t
  · exact peak_read_even _ u
  · exact peak_read_even _ c
  · exact peak_read_even _ s
  exact ten_odd _ r

theorem PeakData.ten_entry (h : PeakData A.valuation y w) :
    peakBi 1*peakPrim (peakParam y w)=tenEntry (NormalB.target y) w :=
  (ten_odd _ h.entry_zero).trans (peak_forced_entry (NormalB.target_top y) w)

theorem PeakData.ten_quartic (h : PeakData A.valuation y w) {z a b : K}
    (ht : z*w.t.fst=1) (hb : b=a*(z^2*w.c.fst)) :
    tenQuartic (peakJetLabels y 1) (tenQuarticInput w z) (peakParam y w) z a b=0 := by
  obtain ⟨ha,hu,hd,hf,hg,_,ht',_,hc,hs,hr⟩ := h.pure
  let j := TrivSqZeroExt.inlHom K K
  have twist : Tenth.twist (peakFwd peakPrim (tenQuarticInput w z)) (peakBi 1)=
      tenStub w 0 0 (peakPrim z*w.s) (peakPrim z*w.r) := by
    apply rowInput_ext
    · exact peak_read_even _ ha
    · exact ten_odd _ hu
    · exact peak_read_even _ hd
    · exact peak_read_even _ hf
    · exact ten_odd _ hg
    · rfl
    · rfl
    · rfl
    · rfl
    · change j (z*w.s.fst)=j z*w.s
      rw [map_mul,show j w.s.fst=w.s from peak_read_even _ hs]
    change peakBi 1*j (z*w.r.snd)=j z*w.r
    rw [map_mul,mul_left_comm,show peakBi 1*j w.r.snd=w.r from ten_odd _ hr]
  rw [tenQuartic,Tenth.Rescaled.family,h.jet_labels 1 one_ne_zero,twist,h.ten_entry]
  apply PolarFinite.ten_quartic (NormalB.target_top y) h.solve
  · change j z*w.t=1
    rw [←show j w.t.fst=w.t from peak_read_even _ ht',←map_mul,ht,map_one]
  change j b=j a*(j z^2*w.c)
  rw [hb,map_mul,map_mul,map_pow,show j w.c.fst=w.c from peak_read_even _ hc]

theorem PeakData.ten_vertical (h : PeakData A.valuation y w)
    {z a b l k e : K} (hz : z*w.c.fst=1) (hb : b=a*(w.c.fst*w.x.fst))
    (hk : k=l*(w.c.fst*w.x.fst)) (he : e=l*(w.c.fst*(w.u.fst-2*w.t.fst))) :
    tenVertical (peakJetLabels y 1) {(tenFull w) with c:=0} (peakParam y w) z a b l k e=0 := by
  obtain ⟨_,_,_,_,_,hx,ht,hu,hc,_,_⟩ := h.pure
  let j := TrivSqZeroExt.inlHom K K
  have twist : Tenth.twist (peakFwd peakPrim {(tenFull w) with c:=0}) (peakBi 1)=
      {w with c:=0} :=
    congrArg (fun d=>{d with c:=0}) (ten_twist w h.pure)
  have c : j w.c.fst=w.c := peak_read_even _ hc
  have x : j w.x.fst=w.x := peak_read_even _ hx
  have t : j w.t.fst=w.t := peak_read_even _ ht
  have u : j w.u.fst=w.u := peak_read_even _ hu
  have p : j z*w.c=1 := by rw [←c,←map_mul,hz,map_one]
  have q : j b=j a*(w.c*w.x) := by rw [hb,map_mul,map_mul,c,x]
  have r : j k=j l*(w.c*w.x) := by rw [hk,map_mul,map_mul,c,x]
  have s : j e=j l*(w.c*(w.u-2*w.t)) := by
    rw [he,map_mul,map_mul,map_sub,map_mul,map_ofNat,c,u,t]
  rw [tenVertical,Tenth.Vertical.family,h.jet_labels 1 one_ne_zero,twist,h.ten_entry]
  exact PolarFinite.ten_vertical (NormalB.target_top y) h.solve p q r s

#print axioms tenQuartic
#print axioms tenVertical
#print axioms ten_quartic_map
#print axioms ten_vertical_map
#print axioms tenQuarticInput
#print axioms ten_twist
#print axioms PeakData.ten_entry
#print axioms PeakData.ten_quartic
#print axioms PeakData.ten_vertical
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]

def tenRescaled (A : ValuationSubring K) (w : RowInput (DualNumber K)) (z : K) :
    RowInput (ResidueField A) :=
  ⟨red A w.a.fst,red A w.b.snd,red A w.d.fst,red A w.f.fst,red A w.g.snd,
    0,0,0,0,red A (z*w.s.fst),red A (z*w.r.snd)⟩

theorem PeakData.ten_rescaled (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    {z a b : K} (ht : z*w.t.fst=1) (hz : A.valuation z<1)
    (hs : A.valuation (z*w.s.fst)≤1) (hr : A.valuation (z*w.r.snd)≤1)
    (da : A.valuation a≤1) (db : A.valuation b≤1) (hb : b=a*(z^2*w.c.fst)) :
    Tenth.Rescaled.test (red A (y 29).snd) (tenRescaled A w z)
      (red A (peakParam y w)) (red A a) (red A b) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hp := h.ten_param hc
  obtain ⟨t,up,down⟩ := h.ten_label_lift
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      0,0,0,0,liftTo A _ hs,liftTo A _ hr⟩
  have dd (x : K) (b : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x b)=red A x := (red_of (liftTo A x b)).symm
  have dw : peakFwd (IsLocalRing.residue A) q=tenRescaled A w z := by
    simp only [peakFwd,tenRescaled,q,dd,map_zero]
  have s : tenQuartic (A.subtype ∘ t) (peakFwd A.subtype q) (peakParam y w) z a b=0 :=
    by rw [up];exact h.ten_quartic ht hb
  have r := ten_transfer
    (ten_quartic_map A.subtype t q (liftTo A _ hp) (liftTo A _ hz.le) (liftTo A _ da) (liftTo A _ db))
    (ten_quartic_map (IsLocalRing.residue A) t q (liftTo A _ hp) (liftTo A _ hz.le) (liftTo A _ da)
      (liftTo A _ db)) s
  rw [down,dw,dd,dd,dd,dd,(red_vanish hz.le).mpr hz] at r
  exact r

def tenStanding (A : ValuationSubring K) (w : RowInput (DualNumber K)) :
    RowInput (ResidueField A) :=
  ⟨1,red A w.b.snd,red A w.d.fst,red A w.f.fst,red A w.g.snd,
    red A w.x.fst,red A w.t.fst,red A w.u.fst,0,0,0⟩

theorem PeakData.ten_standing (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (ha : w.a.fst=1) (hx : A.valuation w.x.fst≤1)
    (ht : A.valuation w.t.fst≤1) (hu : A.valuation w.u.fst≤1)
    (hs : A.valuation w.s.fst<1) (hr : A.valuation w.r.snd<1)
    (hp : A.valuation (peakParam y w)<1) (hc0 : 1<A.valuation w.c.fst)
    {a b l k e : K} (da : A.valuation a≤1) (db : A.valuation b≤1)
    (dl : A.valuation l≤1) (dk : A.valuation k≤1) (de : A.valuation e≤1)
    (b0 : b=a*(w.c.fst*w.x.fst)) (k0 : k=l*(w.c.fst*w.x.fst))
    (e0 : e=l*(w.c.fst*(w.u.fst-2*w.t.fst))) :
    Tenth.Vertical.test (red A (y 29).snd) (tenStanding A w)
      (red A a) (red A b) (red A l) (red A k) (red A e) := by
  let _ : Algebra ℚ A := Model.ringStructure hc
  have hz : A.valuation w.c.fst⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hc0
  have hz' := inv_mul_cancel₀ (A.valuation.pos_iff.mp (zero_lt_one.trans hc0))
  obtain ⟨t,up,down⟩ := h.ten_label_lift
  let q : RowInput A :=
    ⟨liftTo A _ h.a,liftTo A _ h.b,liftTo A _ h.d,liftTo A _ h.f,liftTo A _ h.g,
      liftTo A _ hx,liftTo A _ ht,liftTo A _ hu,0,liftTo A _ hs.le,liftTo A _ hr.le⟩
  have dd (x : K) (b : A.valuation x≤1) :
      IsLocalRing.residue A (liftTo A x b)=red A x := (red_of (liftTo A x b)).symm
  have dw : peakFwd (IsLocalRing.residue A) q=tenStanding A w := by
    simp only [peakFwd,tenStanding,q,dd,map_zero,ha,red_one,
      (red_vanish hs.le).mpr hs,(red_vanish hr.le).mpr hr]
  have s : tenVertical (A.subtype ∘ t) (peakFwd A.subtype q) (peakParam y w)
      w.c.fst⁻¹ a b l k e=0 := by rw [up];exact h.ten_vertical hz' b0 k0 e0
  have r := ten_transfer
    (ten_vertical_map A.subtype t q (liftTo A _ hp.le) (liftTo A _ hz.le) (liftTo A _ da)
      (liftTo A _ db) (liftTo A _ dl) (liftTo A _ dk) (liftTo A _ de))
    (ten_vertical_map (IsLocalRing.residue A) t q (liftTo A _ hp.le) (liftTo A _ hz.le) (liftTo A _ da)
      (liftTo A _ db) (liftTo A _ dl) (liftTo A _ dk) (liftTo A _ de)) s
  rw [down,dw,dd,dd,dd,dd,dd,dd,dd,(red_vanish hp.le).mpr hp,(red_vanish hz.le).mpr hz] at r
  exact r

#print axioms tenRescaled
#print axioms PeakData.ten_rescaled
#print axioms tenStanding
#print axioms PeakData.ten_standing
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MultiplicationBudget.StagesB MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Dilation
open MultiplicationBudget.BReflection.GeometricMass
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
open MF25.ReflectionSixthPacket.Source
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Peak
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MultiplicationBudget.BReflection.GeometricMass.Tail
local instance (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T

variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : Fin 31→DualNumber K}
    {w : RowInput (DualNumber K)} {o : K}
variable [Algebra PencilField K] [CharZero (ResidueField A)]
open MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Vertical
  (basis unbounded_product unbounded_shift no_finite)

/-- A quartic pole with both relative shifts bounded is excluded. The
constant ratio c/t² may specialize to zero, a finite unit or infinity. -/
theorem PeakData.ten_quartic_impossible (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : w.a.fst=1)
    (sg : 15*red A w.d.fst^2-3*red A w.d.fst+4≠0) (t : 1<A.valuation w.t.fst)
    (s : A.valuation (w.t.fst⁻¹*w.s.fst)≤1)
    (r : A.valuation (w.t.fst⁻¹*w.r.snd)≤1) : False := by
  let v := A.valuation
  let z := w.t.fst⁻¹
  have n := v.pos_iff.mp (zero_lt_one.trans t)
  have hz : v z<1 := by rw [show z=w.t.fst⁻¹ from rfl,map_inv₀];exact inv_lt_one_of_one_lt₀ t
  let x := tenRescaled A w z
  let u := red A (y 29).snd
  let p := red A (peakParam y w)
  let Q := z^2*w.c.fst
  have unit : x.a=1 := by change red A w.a.fst=1;rw [ha,red_one]
  have hd : Tenth.Rescaled.signedHead u x p := h.ten_head hc ha
  have one : v 1≤1 := (map_one v).le
  have run (j l : K) (dj : v j≤1) (dl : v l≤1) (eq : l=j*Q) :
      Tenth.Rescaled.test u x p (red A j) (red A l) :=
    h.ten_rescaled hc (inv_mul_cancel₀ n) hz s r dj dl eq
  rcases le_or_gt (v Q) 1 with hq|hq
  · have f := run 1 Q one hq (one_mul _).symm
    rw [red_one] at f
    exact Tenth.Rescaled.impossible f rfl rfl rfl rfl unit hd sg (Or.inl rfl)
  have small : v Q⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hq
  have f := run Q⁻¹ 1 small.le one (inv_mul_cancel₀ (v.pos_iff.mp (zero_lt_one.trans hq))).symm
  rw [red_one,(reads.of_lt small).2] at f
  exact Tenth.Rescaled.impossible f rfl rfl rfl rfl unit hd sg (Or.inr ⟨rfl,rfl⟩)

/-- At a constant pole first control c*x, then c*(u-2*t) and finally
specialize the full nine row system without any extra pole hypotheses. -/
theorem PeakData.ten_vertical_impossible (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : w.a.fst=1)
    (sg : 15*red A w.d.fst^2-3*red A w.d.fst+4≠0)
    (hx : A.valuation w.x.fst≤1) (ht : A.valuation w.t.fst≤1)
    (hu : A.valuation w.u.fst≤1) (hs : A.valuation w.s.fst<1)
    (hr : A.valuation w.r.snd<1) (hp : A.valuation (peakParam y w)<1)
    (hc0 : 1<A.valuation w.c.fst) : False := by
  let v := A.valuation
  let q := tenStanding A w
  let σ := red A (y 29).snd
  let B := w.c.fst*w.x.fst
  let D := w.c.fst*(w.u.fst-2*w.t.fst)
  have nz {x : K} (p : 1<v x) : x≠0 := v.pos_iff.mp (zero_lt_one.trans p)
  have small {x : K} (p : 1<v x) : v x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ p
  have delta := h.ten_head hc ha
  dsimp only at delta
  rw [(reads.of_lt hp).2] at delta
  have head : basis σ q := delta
  have zero : v 0≤1 := by rw [map_zero];exact zero_le
  have one : v 1≤1 := (map_one v).le
  have run (a b l k e : K) := h.ten_standing hc ha hx ht hu hs hr hp hc0
    (a:=a) (b:=b) (l:=l) (k:=k) (e:=e)
  have top : v B≤1 := by
    by_contra! big
    have p := run B⁻¹ 1 0 0 0 (small big).le one zero zero zero
      (inv_mul_cancel₀ (nz big)).symm (zero_mul _).symm (zero_mul _).symm
    rw [(reads.of_lt (small big)).2,red_zero,red_one] at p
    exact unbounded_product head rfl rfl rfl p
  have x0 : q.x=0 := by
    apply (red_vanish hx).mpr
    by_contra! unit
    have x := lt_mul_of_one_lt_left (zero_lt_one.trans_le unit) hc0
    exact top.not_gt ((unit.trans_lt x).trans_eq (map_mul v w.c.fst w.x.fst).symm)
  have bot : v D≤1 := by
    by_contra! big
    have m1 : v (D⁻¹*B)<1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le top).trans_lt (small big)
    have p := run 1 B D⁻¹ (D⁻¹*B) 1 one top (small big).le m1.le one
      (one_mul _).symm rfl (inv_mul_cancel₀ (nz big)).symm
    rw [red_one,(reads.of_lt (small big)).2,(reads.of_lt m1).2] at p
    exact unbounded_shift head rfl rfl rfl sg p
  have p := run 1 B 1 B D one top one top bot
    (one_mul _).symm (one_mul _).symm (one_mul _).symm
  rw [red_one] at p
  exact no_finite head rfl rfl rfl x0 p

#print axioms PeakData.ten_quartic_impossible
#print axioms PeakData.ten_vertical_impossible
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
