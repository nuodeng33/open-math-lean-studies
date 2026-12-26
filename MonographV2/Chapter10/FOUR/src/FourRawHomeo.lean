import FourOutputContinuity
open Polynomial SignBudget MF01.General
namespace MF01.FourBoundary
noncomputable section
set_option maxHeartbeats 2000000

abbrev RawDomain := {z : RawWeights 4 // z ∈ fullDegree 4}
abbrev RawChart := (NZ × (Fin 20→ℝ) × CenteredRows) × ScaleSource 4

def freeChange (x : CenteredRows) : CenteredRows :=
  (x.1,x.2.1,Hchange (normalizedShape x) x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,
    Rchange (normalizedShape x) x.2.2.1 x.2.2.2.2.2)
def freeUnchange (x : CenteredRows) : CenteredRows :=
  (x.1,x.2.1,HunChange (normalizedShape x) x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,
    RunChange (normalizedShape x) x.2.2.1 x.2.2.2.2.2)

theorem shape_change (x : CenteredRows) : normalizedShape (freeChange x)=normalizedShape x := rfl
theorem shape_unchange (x : CenteredRows) : normalizedShape (freeUnchange x)=normalizedShape x := rfl

theorem freeChange_left (x : CenteredRows) : freeUnchange (freeChange x)=x := by
  simp [freeChange,freeUnchange,normalizedShape,Hchange_left,Rchange_left]
theorem freeChange_right (x : CenteredRows) : freeChange (freeUnchange x)=x := by
  simp [freeChange,freeUnchange,normalizedShape,Hchange_right,Rchange_right]

theorem normalizedShape_cont : Continuous normalizedShape := by
  unfold normalizedShape; apply continuous_pi; intro i; fin_cases i <;> simp <;> fun_prop

theorem freeChange_cont : Continuous freeChange := by
  have hh := continuous_Hchange.comp (normalizedShape_cont.prodMk
    (continuous_snd.snd.fst : Continuous fun x : CenteredRows => x.2.2.1))
  have hpair : Continuous (fun x : CenteredRows =>
    (normalizedShape x,x.2.2.1,x.2.2.2.2.2)) :=
    normalizedShape_cont.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd.snd.snd)
  have hr := continuous_Rchange.comp hpair
  unfold freeChange
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk
    (hh.prodMk (continuous_snd.snd.snd.fst.prodMk (continuous_snd.snd.snd.snd.fst.prodMk hr))))

theorem freeUnchange_cont : Continuous freeUnchange := by
  have hh := continuous_HunChange.comp (normalizedShape_cont.prodMk
    (continuous_snd.snd.fst : Continuous fun x : CenteredRows => x.2.2.1))
  have hpair : Continuous (fun x : CenteredRows =>
    (normalizedShape x,x.2.2.1,x.2.2.2.2.2)) :=
    normalizedShape_cont.prodMk (continuous_snd.snd.fst.prodMk continuous_snd.snd.snd.snd.snd)
  have hr := continuous_RunChange.comp hpair
  unfold freeUnchange
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk
    (hh.prodMk (continuous_snd.snd.snd.fst.prodMk (continuous_snd.snd.snd.snd.fst.prodMk hr))))

def freeOutputHomeo : CenteredRows ≃ₜ CenteredRows where
  toFun := freeChange
  invFun := freeUnchange
  left_inv := freeChange_left
  right_inv := freeChange_right
  continuous_toFun := freeChange_cont
  continuous_invFun := freeUnchange_cont

def rawBaseHomeo : RawDomain ≃ₜ (FlatRows×ScaleSource 4) :=
  (fullDegreeFreeHomeo 4).trans
    ((freeFlatHomeo.trans flatRowsHomeo).prodCongr (Homeomorph.refl _))

def rawChartHomeo : RawDomain ≃ₜ RawChart :=
  rawBaseHomeo.trans ((Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.prodCongr
    (Homeomorph.refl _) (centeredRowsHomeo.trans freeOutputHomeo))).prodCongr (Homeomorph.refl _))

def getFive (x : RawChart) : Five :=
  let c := x.1.2.2
  let p := c.2.1
  let D := c.2.2.2.1
  (p 2,p 3,D 3,D 2,D 1)

def getOutChart (x : RawChart) : OutChart :=
  let c := x.1.2.2
  let p := c.2.1
  let H := c.2.2.1
  let R := c.2.2.2.2.2
  (x.1.1,c.1 0,(![H 0,H 1,H 2,H 3,p 1,p 0],R,chart (getFive x)))

theorem expansion_poly (d : OutData) (a : ℝ) :
    let h : Fin 7→ℝ := ![d.1 0,d.1 1,d.1 2,0,d.1 3,d.1 4,d.1 5]
    let r : Fin 5→ℝ := ![d.2.1 0,d.2.1 1,d.2.1 2,0,d.2.1 3]
    let q := d.2.2
    taylor a (centeredPoly d) = (highPoly a h q.1)^2+lowPoly a h r q.2.1 q.2.2.1 q.2.2.2 := by
  dsimp
  apply Polynomial.funext
  intro x
  rw [taylor_eval]
  simp [centeredPoly,polyVec,expansion,Fin.sum_univ_succ,highPoly,lowPoly]
  ring

theorem raw_to_chart_output (z : RawDomain) :
    rawMap 4 z.val = outputEncode (getOutChart (rawChartHomeo z)) := by
  let n := (rawNormalizationHomeo 4 z).1
  let f := MF01.General.normalizedFreeHomeo 4 n
  let a := freeFlatHomeo f
  let y := centeredForward (flatForward a).2.2
  have hf : freeToRaw 4 (freeFlatHomeo.symm a)=n.val := by
    unfold a
    rw [Homeomorph.symm_apply_apply]
    exact congrArg Subtype.val ((MF01.General.normalizedFreeHomeo 4).symm_apply_apply n)
  have hn : rawPoly 4 n.val=C (a.val 0)*monoLowerOutput (flatForward a).2.2 := by
    rw [←hf,compiler_free_output]
  have hnorm : rawMap 4 z.val=coeffVec (rawPoly 4 n.val) :=
    (rawNormalization_output_eq 4 z).symm
  rw [hnorm,hn,centered_row_output]
  change coeffVec (C (a.val 0)*normalizedOutput (y.1 0) (normalizedShape y) y.2.2.1 y.2.2.2.2.2) = _
  let p := y.2.1
  let D := y.2.2.2.1
  let H := Hchange (normalizedShape y) y.2.2.1
  let R := Rchange (normalizedShape y) y.2.2.1 y.2.2.2.2.2
  let d : OutData := (![H 0,H 1,H 2,H 3,p 1,p 0],R,chart (p 2,p 3,D 3,D 2,D 1))
  have hE : getOutChart (rawChartHomeo z)=(⟨a.val 0,a.property⟩,y.1 0,d) := rfl
  rw [hE]
  unfold outputEncode
  rw [expansion_poly,normalizedOutput_eq]
  rfl

#print axioms rawChartHomeo
#print axioms expansion_poly
#print axioms raw_to_chart_output
end
end MF01.FourBoundary
