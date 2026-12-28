import Ch10Closure.ODIntervalSeries
import Ch10Closure.PairGuardsExact
namespace Ch10Closure.OneDirection
open ChapterSixVolume Ch10Closure.PairGuardsExact
noncomputable section
def im (a b:Ivl):Ivl:=DyadicIvl.mul scaleI a b
 theorem im_sound {A B:Ivl} {a b:ℝ} (ha:SH A a) (hb:SH B b):SH (im A B) (a*b):=DyadicIvl.mul_holds scaleI_pos ha hb
def iGHead (z:List Ivl):List Ivl:=iHead (iG z) 20 12
def rGHead (z:List ℝ):List ℝ:=rHead (odG z (1/2)) 20 12
def iFH (z:List Ivl):List Ivl:=iHead (iF z) 24 12
def rFH (z:List ℝ):List ℝ:=rHead (odF z (1/2)) 24 12
def iHeadVals (z:List Ivl):List Ivl:=[(iH z).getD 6 iz,(iH z).getD 5 iz,(iH z).getD 3 iz,(iL z).getD 2 iz,(iL z).getD 1 iz]++(iDivMonic (iFH z) (iGHead z) 12).drop 6
def rHeadVals (z:List ℝ):List ℝ:=[(odH z).getD 6 0,(odH z).getD 5 0,(odH z).getD 3 0,(odL z (1/2)).getD 2 0,(odL z (1/2)).getD 1 0]++(rDivMonic (rFH z) (rGHead z) 12).drop 6
 theorem iGHead_sound {z:List Ivl} {x:List ℝ} (h:LH z x):LH (iGHead z) (rGHead x):=iHead_sound (iG_sound h) 20 12
 theorem iFH_sound {z:List Ivl} {x:List ℝ} (h:LH z x):LH (iFH z) (rFH x):=iHead_sound (iF_sound h) 24 12
 theorem iHeadVals_sound {z:List Ivl} {x:List ℝ} (h:LH z x):LH (iHeadVals z) (rHeadVals x):=
  List.rel_append (List.Forall₂.cons (lhGet (iH_sound h) 6) (List.Forall₂.cons (lhGet (iH_sound h) 5) (List.Forall₂.cons (lhGet (iH_sound h) 3) (List.Forall₂.cons (lhGet (iL_sound h) 2) (List.Forall₂.cons (lhGet (iL_sound h) 1) List.Forall₂.nil))))) (lhDrop (iDivMonic_sound (iFH_sound h) (iGHead_sound h) 12) 6)
def iAt (l:List Ivl) (j:Nat):Ivl:=l.getD j iz
def rAt (l:List ℝ) (j:Nat):ℝ:=l.getD j 0
 theorem iAt_sound {l:List Ivl} {r:List ℝ} (h:LH l r) (j:Nat):SH (iAt l j) (rAt r j):=lhGet h j
def iThird (l:List Ivl):Ivl:=
  let u:=iAt l 0;let v:=iAt l 1;let w:=iAt l 2;let d:=iAt l 3;let e:=iAt l 4
  iSub ((w.add w).add ((iSub (iSub w (im u e)) (im v d)).add ((im d e).add (im d e)))) (im u v)
def rThird (l:List ℝ):ℝ:=thirdGuard (rAt l 0) (rAt l 1) (rAt l 2) (rAt l 3) (rAt l 4)
 theorem iThird_sound {l:List Ivl} {r:List ℝ} (h:LH l r):SH (iThird l) (rThird r):=by
  have u:=iAt_sound h 0;have v:=iAt_sound h 1;have w:=iAt_sound h 2;have d:=iAt_sound h 3;have e:=iAt_sound h 4
  have hh:=iSub_sound (DyadicIvl.add_holds (DyadicIvl.add_holds w w) (DyadicIvl.add_holds (iSub_sound (iSub_sound w (im_sound u e)) (im_sound v d)) (DyadicIvl.add_holds (im_sound d e) (im_sound d e)))) (im_sound u v)
  simpa [iThird,rThird,thirdGuard,headH,two_mul,add_mul] using hh
def iDen (l:List Ivl):Ivl:=((iAt l 8).add (im (iAt l 3) (iAt l 6))).add (im (iAt l 4) (iAt l 5))
def rDen (l:List ℝ):ℝ:=rAt l 8+rAt l 3*rAt l 6+rAt l 4*rAt l 5
 theorem iDen_sound {l:List Ivl} {r:List ℝ} (h:LH l r):SH (iDen l) (rDen r):=DyadicIvl.add_holds (DyadicIvl.add_holds (iAt_sound h 8) (im_sound (iAt_sound h 3) (iAt_sound h 6))) (im_sound (iAt_sound h 4) (iAt_sound h 5))
def iAlpha (l:List Ivl) (inv2B:Ivl):Ivl:=iSub (iAt l 3) (im (iDen l) inv2B)
def iBeta (l:List Ivl) (inv2A:Ivl):Ivl:=iSub (iAt l 4) (im (iDen l) inv2A)
def rAlpha (l:List ℝ):ℝ:=alphaD4 (rAt l 3) (rAt l 4) (rAt l 5) (rAt l 6) (rAt l 8)
def rBeta (l:List ℝ):ℝ:=betaD4 (rAt l 3) (rAt l 4) (rAt l 5) (rAt l 6) (rAt l 8)
 theorem alpha_sound {l:List Ivl} {r:List ℝ} {J:Ivl} (h:LH l r) (hj:SH J (2*rAt r 6)⁻¹):SH (iAlpha l J) (rAlpha r):=by
  simpa [iAlpha,rAlpha,rDen,alphaD4,div_eq_mul_inv] using iSub_sound (iAt_sound h 3) (im_sound (iDen_sound h) hj)
 theorem beta_sound {l:List Ivl} {r:List ℝ} {J:Ivl} (h:LH l r) (hj:SH J (2*rAt r 5)⁻¹):SH (iBeta l J) (rBeta r):=by
  simpa [iBeta,rBeta,rDen,betaD4,div_eq_mul_inv] using iSub_sound (iAt_sound h 4) (im_sound (iDen_sound h) hj)
def iq (a b:Ivl):List Ivl:=[io,iz,a,b]++List.replicate 8 iz
def rq (a b:ℝ):List ℝ:=[1,0,a,b]++List.replicate 8 0
 theorem izeros_sound (n:Nat):LH (List.replicate n iz) (List.replicate n (0:ℝ)):=by
  induction n with | zero=>exact List.Forall₂.nil | succ n ih=>exact List.Forall₂.cons iz_sound ih
 theorem iq_sound {A B:Ivl} {a b:ℝ} (ha:SH A a) (hb:SH B b):LH (iq A B) (rq a b):=
  List.rel_append (List.Forall₂.cons io_sound (List.Forall₂.cons iz_sound (List.Forall₂.cons ha (List.Forall₂.cons hb List.Forall₂.nil)))) (izeros_sound 8)
def iW (G Q:List Ivl):List Ivl:=iRoot (iDivMonic G Q 10) 10
def rW (G Q:List ℝ):List ℝ:=rRoot (rDivMonic G Q 10) 10
def iK (G Q:List Ivl):Ivl:=(iW G Q).getD 9 iz
def rK (G Q:List ℝ):ℝ:=(rW G Q).getD 9 0
def iM (G Q:List Ivl):Ivl:=(im ih ((iDivMonic (iW G Q) Q 6).getD 5 iz)).neg
def rM (G Q:List ℝ):ℝ:=-(1/2)*((rDivMonic (rW G Q) Q 6).getD 5 0)
 theorem iW_sound {G Q:List Ivl} {g q:List ℝ} (hg:LH G g) (hq:LH Q q):LH (iW G Q) (rW g q):=iRoot_sound (iDivMonic_sound hg hq 10) 10
 theorem iK_sound {G Q:List Ivl} {g q:List ℝ} (hg:LH G g) (hq:LH Q q):SH (iK G Q) (rK g q):=lhGet (iW_sound hg hq) 9
 theorem iM_sound {G Q:List Ivl} {g q:List ℝ} (hg:LH G g) (hq:LH Q q):SH (iM G Q) (rM g q):=by
  simpa [iM,rM,neg_mul] using ineg_sound (im_sound ih_sound (lhGet (iDivMonic_sound (iW_sound hg hq) hq 6) 5))
def iDet (l:List Ivl) (α β k m:Ivl):Ivl:=
  let A:=iAt l 5;let B:=iAt l 6;let C:=iAt l 7;let D:=iAt l 8;let I:=iAt l 9;let J:=iAt l 10
  let xx:=iSub (iSub (iAt l 0) (iAt l 3)) α
  let yy:=iSub (iSub (iAt l 1) (iAt l 4)) β
  let v1:=(I.add (im α C)).add (im β B)
  let v2:=(J.add (im α D)).add (im β C)
  iSub (iSub (im (im A yy) k) (im xx (iSub (im B k) (im v2 m)))) (im (im v1 yy) m)
def rDet (l:List ℝ) (α β k m:ℝ):ℝ:=(matrixD6 (rAt l 0) (rAt l 1) (rAt l 3) (rAt l 4) (rAt l 5) (rAt l 6) (rAt l 7) (rAt l 8) (rAt l 9) (rAt l 10) α β k m).det
 theorem iDet_sound {l:List Ivl} {r:List ℝ} {α β K M:Ivl} {a b k m:ℝ} (h:LH l r) (ha:SH α a) (hb:SH β b) (hk:SH K k) (hm:SH M m):SH (iDet l α β K M) (rDet r a b k m):=by
  have xx:=iSub_sound (iSub_sound (iAt_sound h 0) (iAt_sound h 3)) ha
  have yy:=iSub_sound (iSub_sound (iAt_sound h 1) (iAt_sound h 4)) hb
  have v1:=DyadicIvl.add_holds (DyadicIvl.add_holds (iAt_sound h 9) (im_sound ha (iAt_sound h 7))) (im_sound hb (iAt_sound h 6))
  have v2:=DyadicIvl.add_holds (DyadicIvl.add_holds (iAt_sound h 10) (im_sound ha (iAt_sound h 8))) (im_sound hb (iAt_sound h 7))
  have hd:=iSub_sound (iSub_sound (im_sound (im_sound (iAt_sound h 5) yy) hk) (im_sound xx (iSub_sound (im_sound (iAt_sound h 6) hk) (im_sound v2 hm)))) (im_sound (im_sound v1 yy) hm)
  convert hd using 1 <;> try rfl
  simp [rDet,matrixD6,Matrix.det_fin_three]; ring
 def iAbsLower (x:Ivl):ℤ:=max x.lo (-x.hi)
 theorem iAbsLower_sound {I:Ivl} {x:ℝ} (h:SH I x): (iAbsLower I:ℝ)≤(scaleI:ℝ)*|x|:=by
  have hs:0≤(scaleI:ℝ):=(by exact_mod_cast scaleI_pos.le)
  unfold iAbsLower;push_cast;apply max_le
  · exact h.1.trans (mul_le_mul_of_nonneg_left (le_abs_self x) hs)
  · calc - (I.hi:ℝ)≤ -(scaleI:ℝ)*x:=by linarith [h.2]
         _ ≤ (scaleI:ℝ)*|x|:=by simpa only [neg_mul,mul_neg] using mul_le_mul_of_nonneg_left (neg_le_abs x) hs
 theorem abs_margin {I:Ivl} {x:ℝ} {a b:ℤ} (h:SH I x) (hb:0<b) (hcheck:a*scaleI<b*iAbsLower I): (a:ℝ)/(b:ℝ) < |x|:=by
  have hs:0<(scaleI:ℝ):=by exact_mod_cast scaleI_pos
  have hb':0<(b:ℝ):=by exact_mod_cast hb
  have h1:(a:ℝ)*(scaleI:ℝ)<(b:ℝ)*(iAbsLower I:ℝ):=by exact_mod_cast hcheck
  have h2:=mul_le_mul_of_nonneg_left (iAbsLower_sound h) hb'.le
  apply (div_lt_iff₀ hb').mpr
  apply lt_of_mul_lt_mul_left ?_ hs.le
  nlinarith only [h1,h2]
end
end Ch10Closure.OneDirection
