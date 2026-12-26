import SixTauRecord
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

@[simp] theorem Matched.meaning_input (g:Array GraphOp) (i:ℕ) (x:ℕ→ℝ):
    (Matched.input g i).meaning x=x i:=rfl
@[simp] theorem Matched.meaning_nat {g:Array GraphOp} (n:ℕ) (x:ℕ→ℝ):
    ((OfNat.ofNat n:Matched g)).meaning x=(n:ℝ):=by
  change ((n:ℚ):ℝ)=(n:ℝ)
  norm_cast

@[simp] theorem Matched.meaning_one {g:Array GraphOp} (x:ℕ→ℝ):
    (1:Matched g).meaning x=1:=by change ((1:ℚ):ℝ)=1; norm_num
@[simp] theorem Matched.meaning_two {g:Array GraphOp} (x:ℕ→ℝ):
    (2:Matched g).meaning x=2:=by change ((2:ℚ):ℝ)=2; norm_num
@[simp] theorem Matched.meaning_three {g:Array GraphOp} (x:ℕ→ℝ):
    (3:Matched g).meaning x=3:=by change ((3:ℚ):ℝ)=3; norm_num

def sixTauD:ℝ:= -3/2
def sixTauE (x:ℕ→ℝ):ℝ:=(1-3*x 8)/2
def sixTauZ (x:ℕ→ℝ):ℝ:=x 8+x 12/3-sixTauE x
def sixTauGh (x:ℕ→ℝ):ℝ:=x 0-sixTauD
def sixTauA (x:ℕ→ℝ):ℝ:=x 1-x 11*x 8*sixTauE x-sixTauGh x
def sixTauB (x:ℕ→ℝ):ℝ:=x 9-sixTauZ x*sixTauD-sixTauGh x*x 8
def sixTauRealT (x:ℕ→ℝ):Fin 13→ℝ:=
  sixTvec (x 11) (x 37) (x 8) (sixTauZ x) sixTauD (sixTauE x) (x 5) (sixTauA x) (sixTauB x)
def sixTauRealG (x:ℕ→ℝ):Fin 13→ℝ:=
  sixGvec (sixTauRealT x) (sixHvec (x 8) (sixTauZ x)) (sixTauGh x) (x 2) (x 3) (x 10) (x 4)
def sixTauRealY (x:ℕ→ℝ):Fin 33→ℝ:=meaningVec sixTauRecord.Y x
def sixTauRealF (x:ℕ→ℝ):Fin 21→ℝ:=sixQuot (x 11) (x 37) (sixTauRealY x) (sixTauRealG x)
def sixTauRealW (x:ℕ→ℝ):Fin 34→ℝ:=sixW (x 11) (x 37) (sixTauRealY x) (sixTauRealF x) (sixTauRealG x)

theorem sixTauRecord_sizes :
    sixTauRecord.Y.size=33 ∧ sixTauRecord.H.size=9 ∧ sixTauRecord.L.size=5 ∧
    sixTauRecord.T.size=13 ∧ sixTauRecord.G.size=13 ∧ sixTauRecord.F.size=21 ∧
    sixTauRecord.W.size=13 ∧ sixTauRecord.J.size=13 ∧ sixTauRecord.D.size=9:=by
  decide +kernel

theorem sixTauRealY_top (x:ℕ→ℝ):
    sixTauRealY x 32=1 ∧ sixTauRealY x 31=0 ∧ sixTauRealY x 30=0 ∧
    sixTauRealY x 29=1 ∧ sixTauRealY x 27=x 12:=by
  norm_num [sixTauRealY,sixTauRecord,meaningVec,List.range_succ,List.foldl_append,
    Array.getElem!_set!_self,Array.getElem!_set!_ne,Array.getElem!_eq_getD,
    Array.getD_eq_getD_getElem?,Array.getElem?_replicate]

theorem sixTauH_meaning (x:ℕ→ℝ):
    meaningVec sixTauRecord.H x=sixHvec (x 8) (sixTauZ x):=by
  funext k; fin_cases k <;>
    norm_num [meaningVec,sixTauRecord,sixHvec,sixTauZ,sixTauE,Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?]; ring

theorem sixTauL_meaning (x:ℕ→ℝ):
    meaningVec sixTauRecord.L x=sixLvec sixTauD (sixTauE x):=by
  funext k; fin_cases k <;>
    norm_num [meaningVec,sixTauRecord,sixLvec,sixTauD,sixTauE,Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?]; ring

theorem sixTauT_meaning (x:ℕ→ℝ):
    meaningVec sixTauRecord.T x=sixTauRealT x:=by
  funext k; fin_cases k <;>
    norm_num [meaningVec,sixTauRecord,sixTauRealT,sixTvec,sixTauD,sixTauE,sixTauZ,sixTauGh,sixTauA,sixTauB,
      hscalar,addScaled6,product6,cv6_meaning,evenParts,oddParts,List.range_succ,List.foldl_append,List.map_append,
      Array.getElem!_set!_self,Array.getElem!_set!_ne,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn,List.getElem?_toArray] <;> ring

theorem sixTauG_meaning (x:ℕ→ℝ):
    meaningVec sixTauRecord.G x=sixTauRealG x:=by
  let A := addScaled6 sixTauRecord.T sixTauRecord.H sixTauRecord.gh
  have hA := meaningVec_addScaled sixTauRecord.T sixTauRecord.H
    sixTauRecord_sizes.2.2.2.1 sixTauRecord_sizes.2.1 (by decide:9≤13)
    sixTauRecord.gh x
  let A1:=A.set! 0 (Matched.input sixTauOps 4)
  let A2:=A1.set! 1 (Matched.input sixTauOps 10)
  let A3:=A2.set! 2 (Matched.input sixTauOps 3)
  let A4:=A3.set! 4 (Matched.input sixTauOps 2)
  have hs:A.size=13:=hA.1
  have hs1:A1.size=13:=by simp [A1,hs]
  have hs2:A2.size=13:=by simp [A2,hs1]
  have hs3:A3.size=13:=by simp [A3,hs2]
  have h1:meaningVec A1 x=Function.update (meaningVec A x) (0:Fin 13) (x 4):=
    meaningVec_set A hs (0:Fin 13) (Matched.input sixTauOps 4) x
  have h2:meaningVec A2 x=Function.update (meaningVec A1 x) (1:Fin 13) (x 10):=
    meaningVec_set A1 hs1 (1:Fin 13) (Matched.input sixTauOps 10) x
  have h3:meaningVec A3 x=Function.update (meaningVec A2 x) (2:Fin 13) (x 3):=
    meaningVec_set A2 hs2 (2:Fin 13) (Matched.input sixTauOps 3) x
  have h4:meaningVec A4 x=Function.update (meaningVec A3 x) (4:Fin 13) (x 2):=
    meaningVec_set A3 hs3 (4:Fin 13) (Matched.input sixTauOps 2) x
  change meaningVec A4 x=_
  rw [h4,h3,h2,h1]
  rw [show meaningVec (n:=13) A x=meaningVec sixTauRecord.T x+(sixTauRecord.gh.meaning x)•padSlots (m:=13) (meaningVec (n:=9) sixTauRecord.H x) from hA.2]
  rw [sixTauT_meaning,sixTauH_meaning]
  have hgh:sixTauRecord.gh.meaning x=sixTauGh x:=by
    norm_num [sixTauRecord,sixTauGh,sixTauD,product6,cv6_meaning,evenParts,oddParts,
      List.range_succ,List.map_append,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
      Array.getElem?_ofFn,List.getElem?_toArray]
  simp only [hgh,Matched.meaning_input,sixTauRealG,sixGvec]

theorem sixTauF_meaning (x:ℕ→ℝ):
    meaningVec sixTauRecord.F x=sixTauRealF x:=by
  change meaningVec (matchedQuotStage (Matched.input sixTauOps 11) (Matched.input sixTauOps (12+25)) sixTauRecord.Y sixTauRecord.G 20) x=_
  rw [(matchedQuotStage_meaning _ _ _ _ x sixTauRecord_sizes.1 sixTauRecord_sizes.2.2.2.2.1 20 (by decide)).2]
  rw [sixTauG_meaning]
  rfl

theorem sixTauW_meaning (x:ℕ→ℝ) (k:Fin 13):
    (sixTauRecord.W[k.val]!).meaning x=sixTauRealW x ⟨k.val,by omega⟩:=by
  change ((Array.ofFn (fun i:Fin 13=>sixTauRecord.Y[i.val]!-product6 (Matched.input sixTauOps 11)
    (Matched.input sixTauOps (12+25)) sixTauRecord.F sixTauRecord.G i.val))[k.val]!).meaning x=_
  rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn]
  simp only [k.isLt,dite_eq_left,Option.getD_some,Matched.meaning_sub]
  have hprod:(product6 (Matched.input sixTauOps 11) (Matched.input sixTauOps (12+25))
      sixTauRecord.F sixTauRecord.G k.val).meaning x=
      slotConvolution (x 11) (x 37) (meaningVec (n:=21) sixTauRecord.F x)
        (meaningVec (n:=13) sixTauRecord.G x) ⟨k.val,by omega⟩:=by
    nth_rw 1 [←matched_array_ofFn sixTauRecord.F sixTauRecord_sizes.2.2.2.2.2.1]
    nth_rw 1 [←matched_array_ofFn sixTauRecord.G sixTauRecord_sizes.2.2.2.2.1]
    exact product6_meaning_21_13 _ _ _ _ ⟨k.val,by omega⟩ x
  rw [hprod]
  change sixTauRealY x ⟨k.val,by omega⟩-
    slotConvolution (x 11) (x 37) (meaningVec sixTauRecord.F x) (meaningVec sixTauRecord.G x) ⟨k.val,by omega⟩=_
  rw [sixTauF_meaning,sixTauG_meaning]
  simp [sixTauRealW,sixW,padSlots,show k.val<33 by omega]

#print axioms sixTauT_meaning
#print axioms sixTauF_meaning
#print axioms sixTauW_meaning
end
end ChapterSixVolume
