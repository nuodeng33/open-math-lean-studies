import SixCentralSourceAll
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def sixCentralTlo : Array ℤ :=
  #[3220719,3301679,3364534,3448226,3500085,3493720]
def sixCentralThi : Array ℤ :=
  #[3565014,3646262,3774250,3859602,3903382,3978691]
def sixCentralQmid : Array ℤ :=
  #[-28053629302375,-9805633286705,10345334864352,27102701929875,36161775624624,42512836470794]
def sixCentralT0Q (b:Fin 6):ℚ := (sixCentralTlo.getD b.val 0:ℚ)/10^9
def sixCentralT1Q (b:Fin 6):ℚ := (sixCentralThi.getD b.val 0:ℚ)/10^9
def sixCentralQ0Q (b:Fin 6):ℚ := (sixCentralQmid.getD b.val 0:ℚ)/10^15
def sixCentralLoQ (b:Fin 6):ℚ := ((sixCentralIntervals.getD b.val (0,0)).1:ℚ)
def sixCentralHiQ (b:Fin 6):ℚ := ((sixCentralIntervals.getD b.val (0,0)).2:ℚ)
def sixCentralCornerQ (b:Fin 6):ℚ :=
  let l:=sixCentralLoQ b; let r:=sixCentralHiQ b
  let T0:=sixCentralT0Q b;let T1:=sixCentralT1Q b;let q0:=sixCentralQ0Q b
  max (max |l*T0^2-q0| |l*T1^2-q0|) (max |r*T0^2-q0| |r*T1^2-q0|)

theorem sixCentralT_pos : ∀ b:Fin 6,0<sixCentralT0Q b ∧ 0<sixCentralT1Q b := by decide +kernel

/-- All finite affine-calibration checks retained separately from the
still required graph numeric row inequalities. -/
structure SixCentralBoxChecks (d:SixBoxAffine) (b:Fin 6) : Prop where
  den:d.den≠0
  inv:∀ i j:Fin 12,(∑ k,d.Bint i k*d.Cint k j)%1009=if i=j then 1 else 0
  extShape:∀ j:Fin 26,∀ k:Fin 38,k.val≠j.val→d.aQ (12+j.val) k.val=0
  extPos:∀ j:Fin 26,0<d.aQ (12+j.val) j.val
  radPos:∀ i:Fin 12,0<d.rQ i
  guard:-(sixCentralT1Q b)^3<d.cQ 11-d.widthQ 11 ∧
    d.cQ 11+d.widthQ 11< -(sixCentralT0Q b)^3
  center:∀ j:Fin 26,j.val≠3→d.cQ (12+j.val)=0
  radius:∀ j:Fin 26,j.val≠3→d.aQ (12+j.val) j.val=
    sixCentralH b j*(sixCentralT1Q b)^sixTau00ExtWeight j
  qcenter:d.cQ 15=sixCentralQ0Q b
  qradius:sixCentralCornerQ b≤d.aQ 15 3

theorem sixCentral_checked_chart (d:SixBoxAffine)(b:Fin 6)(hc:SixCentralBoxChecks d b)
    (a:Fin 33→ℝ)(c γ:ℝ)
    (hg:γ^2=1)(h32:a 32=1)(h31:a 31=0)(h30:a 30=0)(h29:a 29=1)
    (hTarget:∀ j:Fin 26,j.val≠3→|sixTau00TargetExterior a c j|≤(sixCentralH b j:ℝ))
    (hq:sixCentralContains b (sixTau00TargetExterior a c 3))
    (hm:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(d.Breal.mulVec (fun j=>evalGraphReal sixTauOps (d.input v) sixTauEnds[j.val]!)) i-
        (d.rQ i:ℝ)*rightPart (m:=26) (n:=12) v i|<(d.rQ i:ℝ)):
    Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a):=by
  have hT0:0<(sixCentralT0Q b:ℝ):=by exact_mod_cast (sixCentralT_pos b).1
  have hT1:0<(sixCentralT1Q b:ℝ):=by exact_mod_cast (sixCentralT_pos b).2
  have hguard(v:Fin 38→ℝ)(hv:∀ j,|v j|≤1):
      -(sixCentralT1Q b:ℝ)^3<d.input v 11 ∧ d.input v 11< -(sixCentralT0Q b:ℝ)^3 :=by
    have h:=d.input_guard 11 (-(sixCentralT1Q b)^3) (-(sixCentralT0Q b)^3)
      hc.guard.1 hc.guard.2 v hv
    push_cast at h
    exact h
  have hpos(j:Fin 26):0<d.extRadius j:=by
    change 0<(d.aQ (12+j.val) j.val:ℝ)
    exact_mod_cast hc.extPos j
  have hp(i:Fin 12):0<(d.rQ i:ℝ):=by exact_mod_cast hc.radPos i
  have hcenter(j:Fin 26)(hj:j.val≠3):d.extCenter j=0:=by
    change (d.cQ (12+j.val):ℝ)=0
    exact_mod_cast hc.center j hj
  have hrad(j:Fin 26)(hj:j.val≠3):d.extRadius j=
      (sixCentralH b j:ℝ)*(sixCentralT1Q b:ℝ)^sixTau00ExtWeight j :=by
    have h:=congrArg (fun q:ℚ=>(q:ℝ)) (hc.radius j hj)
    push_cast at h
    exact h
  have hqc:d.extCenter 3=(sixCentralQ0Q b:ℝ):=by
    change (d.cQ 15:ℝ)=(sixCentralQ0Q b:ℝ)
    exact_mod_cast hc.qcenter
  have hrq:sixCentralCornerRadius (sixCentralLoQ b:ℝ) (sixCentralHiQ b:ℝ)
      (sixCentralT0Q b:ℝ) (sixCentralT1Q b:ℝ) (sixCentralQ0Q b:ℝ)≤d.extRadius 3:=by
    have h:((sixCentralCornerQ b:ℚ):ℝ)≤(d.aQ 15 3:ℝ):=by exact_mod_cast hc.qradius
    simp only [sixCentralCornerQ,Rat.cast_max,Rat.cast_abs,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow] at h
    exact h
  have hq':(sixCentralLoQ b:ℝ)≤sixTau00TargetExterior a c 3 ∧
      sixTau00TargetExterior a c 3≤(sixCentralHiQ b:ℝ):=by
    simpa [sixCentralLoQ,sixCentralHiQ,sixCentralContains] using hq
  exact sixCentral_chart_from_affine d a c γ (sixCentralT0Q b:ℝ) (sixCentralT1Q b:ℝ)
    (sixCentralLoQ b:ℝ) (sixCentralHiQ b:ℝ) (sixCentralQ0Q b:ℝ)
    (fun j=>(sixCentralH b j:ℝ)) hg h32 h31 h30 h29 hT0 hT1 hguard hc.extShape hpos hc.den hc.inv hp
    hTarget hq' hcenter hrad hqc hrq hm

#print axioms sixCentral_checked_chart
end
end ChapterSixVolume
