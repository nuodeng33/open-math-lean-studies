import SixQRawChart
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Original raw exterior coordinate for a central slot which was not
replaced by the q preprocessing. -/
def sixQExteriorIndex (i:Fin 25):Fin 26 :=
  ⟨if i.val=2 then 2 else i.val-1,by split <;> omega⟩

theorem sixQExteriorIndex_source (i:Fin 25)(h0:i≠0)(h1:i≠1)(h3:i≠3):
    sixOuterSourceIndex (12+i.val)=12+(sixQExteriorIndex i).val:=by
  have h0':i.val≠0:=fun h=>h0 (Fin.ext h)
  have h1':i.val≠1:=fun h=>h1 (Fin.ext h)
  have h3':i.val≠3:=fun h=>h3 (Fin.ext h)
  unfold sixOuterSourceIndex sixQExteriorIndex
  by_cases h2:i.val=2
  · simp [h2]
  · have hI:16≤12+i.val ∧ 12+i.val≤36:=by omega
    rw [ite_eq_right (by omega:12+i.val≠11),ite_eq_left hI]
    simp only [ite_eq_right h2]
    omega

theorem sixQExteriorIndex_rest (i:Fin 25)(h0:i≠0)(h1:i≠1)(h3:i≠3):
    let j:=sixQExteriorIndex i
    j.val≠0 ∧ j.val≠1 ∧ j.val≠24 ∧ j.val≠25 ∧
    sixOuterSlot (sixQRestIndex j)=sixTauExternalSlot i:=by
  have h0':i.val≠0:=fun h=>h0 (Fin.ext h)
  have h1':i.val≠1:=fun h=>h1 (Fin.ext h)
  have h3':i.val≠3:=fun h=>h3 (Fin.ext h)
  dsimp only
  let j:=sixQExteriorIndex i
  have hj : j.val=if i.val=2 then 2 else i.val-1:=rfl
  have hj2:2≤j.val:=by rw [hj];split <;> omega
  have hj24:j.val<24:=by rw [hj];split <;> omega
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  unfold sixOuterSlot sixQRestIndex
  rw [dite_eq_left hj24]
  congr 1
  apply Fin.ext
  change (if j.val=2 then 1 else j.val)+1=i.val
  rw [hj]
  by_cases h2:i.val=2
  · simp [h2]
  · have hne:i.val-1≠2:=by omega
    simp only [ite_eq_right h2,ite_eq_right hne]
    omega

theorem sixQRaw_rest (x:Fin 31→ℝ)(s:ℝ)(i:Fin 25)
    (h0:i≠0)(h1:i≠1)(h3:i≠3):
    let u:=sixCenteredInput x
    let a:=sixSourceShiftSlots u (u 30/16) (u 29)
    let T:=sixOuterScale (a 27) (Real.sqrt |a 25|) s
    sixQRaw x s (sixQExteriorIndex i)=sixNormSlots T a (sixTauExternalSlot i):=by
  obtain ⟨hn0,hn1,hn24,hn25,hslot⟩:=sixQExteriorIndex_rest i h0 h1 h3
  simp only [sixQRaw,ite_eq_right hn0,ite_eq_right hn1,ite_eq_right hn24,ite_eq_right hn25,hslot,
    sixNormSlots,sixShiftWeight]

/-- A selected original q rectangle's exact calibrated raw graph root
produces the original source polynomial with six multiplications. -/
theorem sixQ_box_from_affine (d:SixBoxAffine)(b:Fin 10)(x:Fin 31→ℝ)(sig:ℤ)(S:ℝ)
    (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57)
    (hsig:sig= -1∨sig=1)
    (hrect:let u:=sixCenteredInput x
      let a:=sixSourceShiftSlots u (u 30/16) (u 29)
      let dd:=Real.sqrt |a 25|
      a 25=(sig:ℝ)*dd^2 ∧ sixOuterContains b sig (|a 27|/dd) (a 28/dd^2))
    (hguard:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→0<d.input v 11 ∧ d.input v 11≤S)
    (hshape:∀ j:Fin 26,∀ k:Fin 38,k.val≠j.val→d.aQ (12+j.val) k.val=0)
    (hpos:∀ j,0<d.extRadius j)(hden:d.den≠0)
    (hInv:∀ i j:Fin 12,(∑ k,d.Bint i k*d.Cint k j)%1009=if i=j then 1 else 0)
    (hp:∀ i:Fin 12,0<(d.rQ i:ℝ))
    (hA:d.extCenter 0-d.extRadius 0≤sixQALo b ∧ sixQAHi b≤d.extCenter 0+d.extRadius 0)
    (hP:d.extCenter 1-d.extRadius 1≤sixQPLo b ∧ sixQPHi b≤d.extCenter 1+d.extRadius 1)
    (hRest:∀ j:Fin 26,2≤j.val→j.val<24→d.extCenter j=0 ∧
      d.extRadius j=sixQRestH j*(S/57)^sixQRestW j)
    (hτ:d.extCenter 24=0 ∧ d.extRadius 24=(S/57)^3)
    (hκ:d.extCenter 25=0 ∧ d.extRadius 25=((68/5:ℝ)/16)*(S/57)^4)
    (hm:∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(d.Breal.mulVec (fun j=>evalGraphReal (sixQFamilyOps sig) (d.input v)
        (sixQFamilyEnds sig)[j.val]!)) i-
        (d.rQ i:ℝ)*rightPart (m:=26) (n:=12) v i|<(d.rQ i:ℝ)):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  let raw:=(fun (v:Fin 38→ℝ)=>sixQRaw x (d.input v 11))
  have hrawcont(j:Fin 26):Continuous (fun v=>raw v j):=sixQRaw_continuous x d j
  have hrawbound(v:Fin 38→ℝ)(hv:∀ j,|v j|≤1)(j:Fin 26):
      |raw v j-d.extCenter j|≤d.extRadius j:=by
    have hs:=hguard v hv
    exact sixQRaw_bound x hg hdom d b sig (d.input v 11) S hs.1 hs.2 hrect.2
      hA hP hRest hτ hκ j
  obtain ⟨v,hv,he,hz⟩:=d.joint_root (sixQFamilyOps sig) (fun j=>(sixQFamilyEnds sig)[j.val]!)
    hden hInv hp (d.req raw) (d.req_continuous raw hrawcont) (d.req_bound raw hpos hrawbound) hm
  let z:=d.input v
  apply sixSource_q_outer_from_original_graph x z sig hg hdom hsig (hguard v hv).1 _ hz
  refine ⟨hrect.1,?_,?_,?_,?_,?_⟩
  · exact d.exterior_at_joint hshape hpos raw v he (0:Fin 26)
  · exact d.exterior_at_joint hshape hpos raw v he (1:Fin 26)
  · exact d.exterior_at_joint hshape hpos raw v he (24:Fin 26)
  · exact d.exterior_at_joint hshape hpos raw v he (25:Fin 26)
  · intro i h0 h1 h3
    rw [sixQExteriorIndex_source i h0 h1 h3]
    exact (d.exterior_at_joint hshape hpos raw v he (sixQExteriorIndex i)).trans
      (sixQRaw_rest x (z 11) i h0 h1 h3)

/-- The ten original signed q rectangles supply the entire q-dominant regime. -/
theorem sixSource_q_all_charts
    (hcharts:∀ b:Fin 10,∀ (x:Fin 31→ℝ) (sig:ℤ),
      sixCenteredInput x 29≠0→
      sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
        (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57→
      (sig= -1∨sig=1)→
      (let u:=sixCenteredInput x
       let a:=sixSourceShiftSlots u (u 30/16) (u 29)
       let dd:=Real.sqrt |a 25|
       a 25=(sig:ℝ)*dd^2 ∧ sixOuterContains b sig (|a 27|/dd) (a 28/dd^2))→
      Computes (inputs ℝ) 6 (centeredPoly 32 x))
    (x:Fin 31→ℝ) (hg:sixCenteredInput x 29≠0)
    (hdom:sixSourceMax x=Real.sqrt |sixSourceQ (sixCenteredInput x)
      (sixCenteredInput x 30/16) (sixCenteredInput x 29)|/57):
    Computes (inputs ℝ) 6 (centeredPoly 32 x):=by
  obtain ⟨_,_,sig,hsig,hq,_,_,_,⟨b,hbox⟩⟩:=sixSource_q_dominant x hg hdom
  exact hcharts b x sig hg hdom hsig ⟨hq,hbox⟩

#print axioms sixQRaw_rest
#print axioms sixQ_box_from_affine
#print axioms sixSource_q_all_charts
end
end ChapterSixVolume
