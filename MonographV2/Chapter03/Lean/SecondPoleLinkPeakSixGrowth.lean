import SecondPoleLinkPeakPlaces
import FirstPeakSixFork
import SecondPoleLinkPeakUpperOffset
import SecondPoleLinkShiftTEnd
import SecondPoleLinkPeakWideFrame

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakFork (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]

def peakSixFork (v : Valuation K Γ) (f t s c : K) : Prop :=
  v (f^2*(c/t^2)^3)<1 ∧
  ((v (f^2*(t/c)^3)<1 ∧ v (c*s/(f*t^2))=1) ∨
   (v (t^2/(s*f))=1 ∧ v (3*(t^2/(s*f))+1)<1))

theorem peak_six_ratios (f t s c Z : K) (r : Z^3=f⁻¹) (nz : Z≠0) :
    let T := Z^4*t
    let S := Z^5*s
    let C₀ := Z^6*c
    f^2*(c/t^2)^3=(C₀/T^2)^3 ∧ f^2*(t/c)^3=(T/C₀)^3 ∧
      c*s/(f*t^2)=C₀*S/T^2 ∧ t^2/(s*f)=S⁻¹*T^2 := by
  have e : f=(Z^3)⁻¹ := by rw [r,inv_inv]
  dsimp only
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow,inv_inv]
    field_simp

theorem PeakOver.six_fork {L Δ : Type} [Field L] [LinearOrderedCommGroupWithZero Δ]
    {v : Valuation K Γ} {f : K→+*L} {u : Valuation L Δ} (h : PeakOver v f u)
    (F t s c : K) (m : peakSixFork u (f F) (f t) (f s) (f c)) :
    peakSixFork v F t s c := by
  unfold peakSixFork
  rw [←h.lt_one (F^2*(c/t^2)^3),←h.lt_one (F^2*(t/c)^3),←h.eq_one (c*s/(F*t^2)),
    ←h.eq_one (t^2/(s*F)),←h.lt_one (3*(t^2/(s*F))+1)]
  simp only [map_add f,map_mul f,map_div₀ f,map_pow f,map_one f,map_ofNat f]
  exact m

theorem peak_six_magnitude (v : Valuation K Γ) (F t s c Z : K)
    (r : Z^3=F⁻¹) (nz : Z≠0)
    (ht : 1<v (Z^4*t))
    (alt : let S := Z^5*s
           let T := Z^4*t
           let C₀ := Z^6*c
           (v T<v C₀ ∧ v C₀<v T^2 ∧ v C₀*v S=v T^2) ∨
             (v S=v T^2 ∧ v C₀<v S ∧ v (3*(S⁻¹*T^2)+1)<1)) :
    peakSixFork v F t s c := by
  obtain ⟨a,b,d,e⟩ := peak_six_ratios F t s c Z r nz
  have p := zero_lt_one.trans ht
  have q := pow_pos p 2
  rw [peakSixFork,a,b,d,e]
  rcases alt with ⟨i,j,k⟩|⟨i,j,k⟩
  · refine ⟨?_,Or.inl ⟨?_,?_⟩⟩
    · rw [map_pow,map_div₀,map_pow]
      exact pow_lt_one₀ zero_le ((div_lt_one₀ q).mpr j) (by decide)
    · rw [map_pow,map_div₀]
      exact pow_lt_one₀ zero_le ((div_lt_one₀ (p.trans i)).mpr i) (by decide)
    rw [map_div₀,map_mul,map_pow,k,div_self q.ne']
  refine ⟨?_,Or.inr ⟨?_,k⟩⟩
  · rw [map_pow,map_div₀,map_pow]
    exact pow_lt_one₀ zero_le ((div_lt_one₀ q).mpr (j.trans_eq i)) (by decide)
  rw [map_mul,map_inv₀,map_pow,i,inv_mul_cancel₀ q.ne']

#print axioms peakSixFork
#print axioms peak_six_ratios
#print axioms PeakOver.six_fork
#print axioms peak_six_magnitude

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

theorem PeakData.six_wide (h : PeakData A.valuation y w) (hc : CenteredAtZero A.valuation)
    (a : A.valuation w.a.fst<1) (f : w.f.fst=1) (t : 1<A.valuation w.t.fst) :
    let v := A.valuation
    (v w.t.fst<v w.c.fst ∧ v w.c.fst<v w.t.fst^2 ∧ v w.c.fst*v w.s.fst=v w.t.fst^2) ∨
      (v w.s.fst=v w.t.fst^2 ∧ v w.c.fst<v w.s.fst ∧ v (3*(w.s.fst⁻¹*w.t.fst^2)+1)<1) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  have b : A.valuation w.b.fst<1 := by rw [h.pure.2.1,map_zero];exact zero_lt_one
  have g : A.valuation w.g.fst<1 := by rw [h.pure.2.2.2.2.1,map_zero];exact zero_lt_one
  have f0 : A.valuation w.f.fst=1 := by rw [f,map_one]
  rcases Wide.sixth_fork h.even hc a b f0 g t with ⟨_,_,_,j⟩|⟨i,j,_,k⟩
  · exact Or.inl j
  refine Or.inr ⟨i,j,?_⟩
  let z := w.s.fst⁻¹*w.t.fst^2
  have k' : reads A z (-red A w.f.fst/3) := k
  have o := reads.of_le (show A.valuation (1:K)≤1 by rw [map_one])
  have u := ((k'.twice.add k').add o)
  rw [f,red_one,show (2:K)*z+z+1=3*z+1 by ring,
    show (2:ResidueField A)*(-1/3)+(-1/3)+1=0 by norm_num] at u
  exact (red_vanish u.1).mp u.2

#print axioms PeakData.six_wide
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
open MF25.ReflectionSixthPacket.Source
noncomputable section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14500
open MultiplicationBudget.BReflection.GeometricMass
open MultiplicationBudget.BReflection.GeometricMass.Peak
local instance localPeakLast (T : Type) [CommRing T] [Algebra ℚ T] :
    Algebra ℚ (DualNumber T) := secondDualRatAlgebra T
open IsLocalRing MultiplicationBudget.BReflection.GeometricMass.Tail
open MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket
variable {K : Type} [Field K] [CharZero K] {A : ValuationSubring K}
    {y : Fin 31→DualNumber K} {w : RowInput (DualNumber K)}

namespace PeakUpper
variable [Algebra PencilField K] (d : PeakUpper A y w) (hc : CenteredAtZero A.valuation)
include d hc

theorem limits :
    let Y := NormalB.target y
    let F := peakShift Y w
    let n := (F 5).N.snd
    let v := A.valuation
    v n=1 ∧ v ((F 7).D.snd-n*w.f.fst)<1 ∧ v ((F 5).Xs.snd-2*n*w.f.fst)<1 ∧
      v (F 7).Cc.snd<1 ∧ v (F 7).U.snd<1 ∧ (F 7).Xs.snd= -2*w.g.snd := by
  let Y := NormalB.target y
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let G := finiteHighTriple Y w 0
  let F := peakShift Y w
  let e := (P.coeff 11).snd
  let n := (F 5).N.snd
  let v := A.valuation
  let b := (W.coeff 1).snd
  let k := (L.coeff 3-P.coeff 11).snd
  let D := (V.coeff 6).fst-(W.coeff 2).fst
  have hy : Centered Y 32 := NormalB.target_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
    change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
    rw [hT.P9,hT.P11,mul_assoc]
  obtain ⟨t,_,u,p,r,l⟩ := d.data.prefix_grade hc d.small
  have h7 : (P.coeff 7).snd-e*(V.coeff 4).fst=G.snd := by
    have h : P.coeff 7-P.coeff 11*V.coeff 4=G := by
      obtain ⟨hh,hv,_,_,h7⟩ := zero_section_shifts hy w
      unfold P V G T
      rw [h7,(sectionT_ok hy w).P11,hh,hv,add_sub_cancel_right]
      rfl
    have h' := congrArg TrivSqZeroExt.snd h
    change (P.coeff 7).snd-((P.coeff 11).fst*(V.coeff 4).snd+e*(V.coeff 4).fst)=_ at h'
    rwa [show (P.coeff 11).fst=0 from (p 11).1,zero_mul,zero_add] at h'
  have hf : v w.f.fst=1 := by rw [d.unit,map_one]
  have he : v e<1 := by
    unfold e P T
    rw [←peak_forced_entry hy]
    exact d.data.entry_small hc d.small
  have a := d.fifth hc
  have h0 : v G.snd<1 := (d.data.prefix_limits hc d.small).2.2.2 a.2.1
  obtain ⟨hd,hx,hc',hu,hg⟩ := disp_odd_project v hy hT.cent hT.L7 hT.P10 h9 le_rfl
    (by rw [map_one];exact u) (by rw [map_one];exact p)
    (by rw [map_one];exact r) (by rw [map_one];exact l)
  have hb : v b<1 := (d.lower hc).2
  have hd' : v D≤1 := v.map_sub_le (u 6).2 (r 2).2
  obtain ⟨hC,hU⟩ := disp_odd_small v w.f.fst (P.coeff 7).snd G.snd e
    (V.coeff 6).fst (V.coeff 4).fst (T.coeff 8).fst ((T.coeff 6).fst-(V.coeff 2).fst)
    (F 7).Cc.snd (F 7).U.snd ((shiftR0 (Y/ₘT) V).coeff 5).snd hf.le
    (h0.trans_eq hf.symm) (by rw [hf,one_pow];exact he) ((u 6).2.trans_eq hf.symm)
    (u 4).2 (t 8).2 (v.map_sub_le (t 6).2 (u 2).2)
    (by rw [hf,one_pow];exact d.offset hc) h7 hc' hu
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have hsf : v w.s.fst*v w.f.fst=v w.t.fst^2 := by rw [hf,mul_one,d.size]
  obtain ⟨hD,hX⟩ := disp_pole_middle v w.t.fst w.s.fst w.f.fst w.g.snd n D b k h2
    d.pole hsf hf.le hb a.1 hd' ((d.small_J hc).trans_eq hf.symm)
  change (F 7).D.snd= -k+(n+b)*(L.coeff 6).fst+D*(L.coeff 5).snd at hd
  change (F 5).Xs.snd= -2*k+2*(n+2*b)*(L.coeff 6).fst at hx
  change (F 7).Xs.snd= -2*(L.coeff 5).snd at hg
  have j : L.coeff 6=w.f := hT.L6
  have i : L.coeff 5=w.g := hT.L5
  rw [j,i] at hd
  rw [j] at hx
  rw [i] at hg
  rw [←hd,hf] at hD
  rw [←hx,hf] at hX
  rw [hf] at hC
  rw [hf,one_pow] at hU
  have hn : v n=1 := (d.leading hc).1
  exact ⟨hn,hD,hX,hC,hU,hg⟩

theorem impossible (e : A.valuation (3*(w.s.fst⁻¹*w.t.fst^2)+1)<1) : False := by
  let v := A.valuation
  let Y := NormalB.target y
  let T := sectionT Y w
  let L := lOf Y T
  let F := peakShift Y w
  let n := (F 5).N.snd
  have h2 : v 2=1 := by simpa using hc.integer_unit 2 (by decide)
  have h3 : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have h7 : v 7=1 := by simpa using hc.integer_unit 7 (by decide)
  have hy : Centered Y 32 := NormalB.target_top _
  have hT : SectionOK Y w T := sectionT_ok hy w
  have h₇ : (F 7).row w.t w.c w.s w.r 0 0=0 := by
    have h : (F 7).row w.t w.c w.s w.r (L.coeff 7) 0=0 := d.data.raw_form 7 (by decide)
    rwa [show L.coeff 7=0 from hT.L7] at h
  have hn₇ : (F 7).N=0 := (shift_seven_coeff (T:=T) (P:=pOf Y T) (L:=L)
    (O:=Y%ₘT) (v_top hy hT.cent) (w_top hy hT.cent)).1
  obtain ⟨b0,b1,_,_,_,_,br₀,_,br₁,bz⟩ := d.data.shift_grade hc d.small 7 (by decide)
  obtain ⟨_,_,_,_,_,_,hT',_,hC,hS,hR⟩ := d.data.pure
  have r := shift_seven_read (F 7) w.t w.c w.s w.r hT' hC hS hR hn₇ h₇
  obtain ⟨hn,hD,hX,hcc,hU,hL⟩ := d.limits hc
  have hf : v w.f.fst=1 := by rw [d.unit,map_one]
  have hsf : v w.s.fst*v w.f.fst=v w.t.fst^2 := by rw [hf,mul_one,d.size]
  have e6 : v (w.s.fst*w.f.fst+3*w.t.fst^2)<v w.t.fst^2 := by
    have p : 0<v w.s.fst := by rw [d.size];exact pow_pos (zero_lt_one.trans d.pole) _
    have u : w.s.fst≠0 := v.pos_iff.mp p
    rw [d.unit,show w.s.fst*1+3*w.t.fst^2=w.s.fst*(3*(w.s.fst⁻¹*w.t.fst^2)+1)
      by field_simp;ring,map_mul,←d.size]
    exact mul_lt_of_lt_one_right p e
  have e5 := (d.fifth hc).2.2 hX
  dsimp only at r
  change (F 7).Xs.snd= -2*w.g.snd at hL
  rw [hL] at r
  have e7 := peak_seven v w.t.fst w.c.fst w.s.fst w.r.snd w.f.fst w.g.snd n
    (F 7).O.snd (F 7).L.snd (F 7).D.snd (F 7).Cc.snd (F 7).U.snd (F 7).V.fst
    (F 7).Xr.fst (F 7).Z.fst d.pole d.size hf d.const.le (d.lower hc).1
    (b0.2.trans (one_mul _).le) (b1.2.trans (one_mul _).le) hD hcc hU br₀.2 br₁.2 bz.2 r
  exact disp_pole_end v w.t.fst w.s.fst w.f.fst w.g.snd n h2 h3 h7 d.pole hn hsf e5 e6 e7

#print axioms limits
#print axioms impossible
end PeakUpper

theorem PeakData.six_middle [Algebra PencilField K] (h : PeakData A.valuation y w)
    (hc : CenteredAtZero A.valuation) (ha : A.valuation w.a.fst<1) (hf : w.f.fst=1)
    (ht : 1<A.valuation w.t.fst) :
    let v := A.valuation
    v w.t.fst<v w.c.fst ∧ v w.c.fst<v w.t.fst^2 ∧ v w.c.fst*v w.s.fst=v w.t.fst^2 := by
  rcases h.six_wide hc ha hf ht with e|⟨s,c,k⟩
  · exact e
  exact (PeakUpper.impossible ⟨h,ha,hf,ht,s,c⟩ hc k).elim

#print axioms PeakData.six_middle
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
