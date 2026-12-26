import FourCenterFourth
open Polynomial SignBudget
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 1200000

abbrev LowerRows := Six × Three × Three × Free4 × Free4 × ℝ × Free4
abbrev CenteredRows := Six × Six × Free4 × Free4 × ℝ × Free4

def centeredForward (x : LowerRows) : CenteredRows :=
  let c := firstTwoCenter x.1
  let p := (thirdForward (c,x.2.1,x.2.2.1)).2
  let L := fourthRowCenter c p x.2.2.2.1
  let R := fourthRowCenter c p x.2.2.2.2.1
  (c,p,fourthU L R,fourthD p L R,x.2.2.2.2.2.1,
    readoutCenter c p x.2.2.2.2.2.1 x.2.2.2.2.2.2)

def centeredBackward (x : CenteredRows) : LowerRows :=
  let c := x.1
  let p := x.2.1
  let q := thirdBackward (c,p)
  let U := x.2.2.1
  let D := fourthDInverse p x.2.2.2.1
  (firstTwoUncenter c,q.2.1,q.2.2,fourthRowUncenter c p (U+D),fourthRowUncenter c p (U-D),
    x.2.2.2.2.1,readoutUncenter c p x.2.2.2.2.1 x.2.2.2.2.2)

theorem centeredLeft (x : LowerRows) : centeredBackward (centeredForward x)=x := by
  rcases x with ⟨r,l,h,L,R,cc,w⟩
  let c := firstTwoCenter r
  let p := (thirdForward (c,l,h)).2
  let LL := fourthRowCenter c p L
  let RR := fourthRowCenter c p R
  have hp : (thirdBackward (c,p)).2=(l,h) := by
    have h := thirdHomeo.left_inv (c,l,h)
    exact congrArg Prod.snd h
  have h4 := fourthPair_left p LL RR
  change (firstTwoUncenter c,(thirdBackward (c,p)).2.1,(thirdBackward (c,p)).2.2,
    fourthRowUncenter c p (fourthU LL RR+fourthDInverse p (fourthD p LL RR)),
    fourthRowUncenter c p (fourthU LL RR-fourthDInverse p (fourthD p LL RR)),
    cc, readoutUncenter c p cc (readoutCenter c p cc w))=_
  rw [firstTwoLeft,hp,h4.1,h4.2,readoutLeft]
  simp [LL,RR,fourthRow_left]

theorem centeredRight (x : CenteredRows) : centeredForward (centeredBackward x)=x := by
  rcases x with ⟨c,p,U,D,cc,P⟩
  have hp : (thirdForward (c,(thirdBackward (c,p)).2.1,(thirdBackward (c,p)).2.2)).2=p := by
    have h := thirdHomeo.right_inv (c,p)
    exact congrArg Prod.snd h
  simp only [centeredForward,centeredBackward,firstTwoRight,hp,fourthRow_right,readoutRight]
  rw [(fourthPair_right p U D).1,(fourthPair_right p U D).2]

theorem continuous_residual3 : Continuous residual3 := by
  unfold residual3; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_lower4Center : Continuous fun x : Six×Free4 => lower4Center x.1 x.2 := by
  unfold lower4Center g1Coeff g2Coeff; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_lower4Uncenter : Continuous fun x : Six×Free4 => lower4Uncenter x.1 x.2 := by
  unfold lower4Uncenter g1Coeff g2Coeff; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_fourthRowCenter : Continuous fun x : Six×Six×Free4 => fourthRowCenter x.1 x.2.1 x.2.2 := by
  unfold fourthRowCenter
  exact (continuous_lower4Center.comp (continuous_fst.prodMk continuous_snd.snd)).add
    (continuous_residual3.comp continuous_snd.fst)
theorem continuous_fourthRowUncenter : Continuous fun x : Six×Six×Free4 => fourthRowUncenter x.1 x.2.1 x.2.2 := by
  unfold fourthRowUncenter
  have h : Continuous fun x : Six×Six×Free4 => (x.1,x.2.2-residual3 x.2.1) :=
    continuous_fst.prodMk (continuous_snd.snd.sub (continuous_residual3.comp continuous_snd.fst))
  have hh := continuous_lower4Uncenter.comp h
  exact hh
theorem continuous_fourthU : Continuous fun x : Free4×Free4 => fourthU x.1 x.2 := by
  unfold fourthU; apply continuous_pi; intro i; fun_prop
theorem continuous_fourthD : Continuous fun x : Six×Free4×Free4 => fourthD x.1 x.2.1 x.2.2 := by
  unfold fourthD; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_fourthDInverse : Continuous fun x : Six×Free4 => fourthDInverse x.1 x.2 := by
  unfold fourthDInverse; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop
theorem continuous_readoutCenter : Continuous fun x : Six×Six×ℝ×Free4 => readoutCenter x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold readoutCenter
  exact (continuous_lower4Center.comp (continuous_fst.prodMk continuous_snd.snd.snd)).add
    (continuous_snd.snd.fst.smul (continuous_residual3.comp continuous_snd.fst))
theorem continuous_readoutUncenter : Continuous fun x : Six×Six×ℝ×Free4 => readoutUncenter x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  unfold readoutUncenter
  have h : Continuous fun x : Six×Six×ℝ×Free4 => (x.1,x.2.2.2-x.2.2.1 • residual3 x.2.1) :=
    continuous_fst.prodMk (continuous_snd.snd.snd.sub
      (continuous_snd.snd.fst.smul (continuous_residual3.comp continuous_snd.fst)))
  have hh := continuous_lower4Uncenter.comp h
  exact hh

theorem centeredForward_cont : Continuous centeredForward := by
  let c (x : LowerRows) := firstTwoCenter x.1
  let p (x : LowerRows) := (thirdForward (c x,x.2.1,x.2.2.1)).2
  let L (x : LowerRows) := fourthRowCenter (c x) (p x) x.2.2.2.1
  let R (x : LowerRows) := fourthRowCenter (c x) (p x) x.2.2.2.2.1
  have hc : Continuous c := firstTwoHomeo.continuous_toFun.comp continuous_fst
  have hpin : Continuous (fun x : LowerRows => (c x,x.2.1,x.2.2.1)) :=
    hc.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)
  have hp : Continuous p := (continuous_thirdForward.comp hpin).snd
  have hLin : Continuous (fun x : LowerRows => (c x,p x,x.2.2.2.1)) :=
    hc.prodMk (hp.prodMk continuous_snd.snd.snd.fst)
  have hRin : Continuous (fun x : LowerRows => (c x,p x,x.2.2.2.2.1)) :=
    hc.prodMk (hp.prodMk continuous_snd.snd.snd.snd.fst)
  have hL := continuous_fourthRowCenter.comp hLin
  have hR := continuous_fourthRowCenter.comp hRin
  have huin : Continuous (fun x : LowerRows => (L x,R x)) := hL.prodMk hR
  have hdin : Continuous (fun x : LowerRows => (p x,L x,R x)) := hp.prodMk huin
  have hu := continuous_fourthU.comp huin
  have hd := continuous_fourthD.comp hdin
  have hreadin : Continuous (fun x : LowerRows => (c x,p x,x.2.2.2.2.2.1,x.2.2.2.2.2.2)) :=
    hc.prodMk (hp.prodMk (continuous_snd.snd.snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd.snd.snd))
  have hr := continuous_readoutCenter.comp hreadin
  unfold centeredForward
  exact hc.prodMk (hp.prodMk (hu.prodMk (hd.prodMk (continuous_snd.snd.snd.snd.snd.fst.prodMk hr))))

theorem centeredBackward_cont : Continuous centeredBackward := by
  let c (x : CenteredRows) := x.1
  let p (x : CenteredRows) := x.2.1
  let q (x : CenteredRows) := thirdBackward (c x,p x)
  let U (x : CenteredRows) := x.2.2.1
  let D (x : CenteredRows) := fourthDInverse (p x) x.2.2.2.1
  have hc : Continuous c := continuous_fst
  have hp : Continuous p := continuous_snd.fst
  have hq := continuous_thirdBackward.comp (hc.prodMk hp)
  have hU : Continuous U := continuous_snd.snd.fst
  have hDin : Continuous (fun x : CenteredRows => (p x,x.2.2.2.1)) := hp.prodMk continuous_snd.snd.snd.fst
  have hD : Continuous D := continuous_fourthDInverse.comp hDin
  have hLin : Continuous (fun x : CenteredRows => (c x,p x,U x+D x)) := hc.prodMk (hp.prodMk (hU.add hD))
  have hRin : Continuous (fun x : CenteredRows => (c x,p x,U x-D x)) := hc.prodMk (hp.prodMk (hU.sub hD))
  have hL := continuous_fourthRowUncenter.comp hLin
  have hR := continuous_fourthRowUncenter.comp hRin
  have hreadin : Continuous (fun x : CenteredRows => (c x,p x,x.2.2.2.2.1,x.2.2.2.2.2)) :=
    hc.prodMk (hp.prodMk (continuous_snd.snd.snd.snd.fst.prodMk continuous_snd.snd.snd.snd.snd))
  have hr := continuous_readoutUncenter.comp hreadin
  have hfirst := firstTwoHomeo.continuous_invFun.comp hc
  unfold centeredBackward
  exact hfirst.prodMk (hq.snd.fst.prodMk (hq.snd.snd.prodMk (hL.prodMk
    (hR.prodMk (continuous_snd.snd.snd.snd.fst.prodMk hr)))))

def centeredRowsHomeo : LowerRows ≃ₜ CenteredRows where
  toFun := centeredForward
  invFun := centeredBackward
  left_inv := centeredLeft
  right_inv := centeredRight
  continuous_toFun := centeredForward_cont
  continuous_invFun := centeredBackward_cont

#print axioms centeredLeft
#print axioms centeredRight
#print axioms centeredRowsHomeo
end
end MF01.FourBoundary
