import SixJDMeaning
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def sixTauRealJD (x:ℕ→ℝ):SixJDRecord:=
  sixJD (x 11) (x 37) (sixTauRealF x) (sixTauRealT x)
    (sixHvec (x 8) (sixTauZ x)) (sixLvec sixTauD (sixTauE x)) (x 7) (x 6)

theorem sixTauJD_meaning (x:ℕ→ℝ):
    meaningVec sixTauRecord.J x=(sixTauRealJD x).J ∧
    meaningVec sixTauRecord.D x=(sixTauRealJD x).D ∧
    sixTauRecord.w.meaning x=(sixTauRealJD x).w ∧ sixTauRecord.wh.meaning x=(sixTauRealJD x).wh:=by
  let R:=matchedJD (Matched.input sixTauOps 11) (Matched.input sixTauOps 37)
    sixTauRecord.F sixTauRecord.T sixTauRecord.H sixTauRecord.L
    (Matched.input sixTauOps 7) (Matched.input sixTauOps 6)
  have h:=matchedJD_meaning (Matched.input sixTauOps 11) (Matched.input sixTauOps 37)
    sixTauRecord.F sixTauRecord.T sixTauRecord.H sixTauRecord.L
    (Matched.input sixTauOps 7) (Matched.input sixTauOps 6) x
    sixTauRecord_sizes.2.2.2.2.2.1 sixTauRecord_sizes.2.2.2.1
    sixTauRecord_sizes.2.1 sixTauRecord_sizes.2.2.1
  dsimp only at h
  rw [sixTauF_meaning,sixTauT_meaning,sixTauH_meaning,sixTauL_meaning] at h
  exact h

theorem sixTauAmeaning (x:ℕ→ℝ): sixTauRecord.a.meaning x=sixW_A (sixTauRealW x):=by
  change sixTauRecord.W[12]!.meaning x=_
  exact sixTauW_meaning x (12:Fin 13)

theorem sixTauCmeaning (x:ℕ→ℝ): sixTauRecord.c.meaning x=sixW_C (sixTauRealW x) (sixTauRealT x):=by
  change (sixTauRecord.W[8]!-sixTauRecord.a*sixTauRecord.T[8]!).meaning x=_
  simp only [Matched.meaning_sub,Matched.meaning_mul,sixTauAmeaning]
  have hw:sixTauRecord.W[8]!.meaning x=sixTauRealW x 8:=sixTauW_meaning x (8:Fin 13)
  rw [hw]
  have ht:=congrFun (sixTauT_meaning x) (8:Fin 13)
  change sixTauRecord.T[8]!.meaning x=_ at ht
  rw [ht]
  rfl

def sixTauWraw (k:ℕ):Matched sixTauOps :=
  sixTauRecord.W[k]!-sixTauRecord.a*sixTauRecord.T[k]!-(if k≤8 then sixTauRecord.c*sixTauRecord.H[k]! else 0)

def sixTauJDraw (k:ℕ):Matched sixTauOps :=
  sixTauRecord.F[k]!-product6 (Matched.input sixTauOps 11) (Matched.input sixTauOps 37) sixTauRecord.J sixTauRecord.D k-
    (if k≤12 then sixTauRecord.w*sixTauRecord.T[k]! else 0)-
    (if k≤8 then sixTauRecord.wh*sixTauRecord.H[k]! else 0)

theorem sixTauWraw_meaning (x:ℕ→ℝ) (k:Fin 13):
    (sixTauWraw k.val).meaning x=sixTauRealW x ⟨k.val,by omega⟩-
      sixW_A (sixTauRealW x)*padSlots (sixTauRealT x) (⟨k.val,by omega⟩:Fin 34)-
      sixW_C (sixTauRealW x) (sixTauRealT x)*padSlots (sixHvec (x 8) (sixTauZ x)) (⟨k.val,by omega⟩:Fin 34):=by
  unfold sixTauWraw
  simp only [Matched.meaning_sub,Matched.meaning_mul,sixTauAmeaning]
  rw [sixTauW_meaning x k]
  have ht:=congrFun (sixTauT_meaning x) k
  change sixTauRecord.T[k.val]!.meaning x=_ at ht
  rw [ht]
  by_cases hk:k.val<9
  · have hk':k.val≤8:=by omega
    have hh:=congrFun (sixTauH_meaning x) ⟨k.val,hk⟩
    change sixTauRecord.H[k.val]!.meaning x=_ at hh
    simp [hk',padSlots,k.isLt,hk,hh,sixTauCmeaning]
  · have hk':¬k.val≤8:=by omega
    simp [hk',padSlots,k.isLt,hk]

theorem sixTauJDraw_meaning (x:ℕ→ℝ) (k:Fin 21):
    (sixTauJDraw k.val).meaning x=padSlots (sixTauRealF x) (⟨k.val,by omega⟩:Fin 22)-
      slotConvolution (x 11) (x 37) (sixTauRealJD x).J (sixTauRealJD x).D ⟨k.val,by omega⟩-
      (sixTauRealJD x).w*padSlots (sixTauRealT x) (⟨k.val,by omega⟩:Fin 22)-
      (sixTauRealJD x).wh*padSlots (sixHvec (x 8) (sixTauZ x)) (⟨k.val,by omega⟩:Fin 22):=by
  obtain ⟨hj,hd,hw,hwh⟩:=sixTauJD_meaning x
  unfold sixTauJDraw
  simp only [Matched.meaning_sub]
  rw [product6_array_13_9 _ _ _ _ sixTauRecord_sizes.2.2.2.2.2.2.2.1
    sixTauRecord_sizes.2.2.2.2.2.2.2.2 ⟨k.val,by omega⟩ x,hj,hd]
  have hf:=congrFun (sixTauF_meaning x) k
  change sixTauRecord.F[k.val]!.meaning x=_ at hf
  rw [hf]
  by_cases ht:k.val<13 <;> by_cases hh:k.val<9
  · have ht':k.val≤12:=by omega
    have hh':k.val≤8:=by omega
    have hT:=congrFun (sixTauT_meaning x) ⟨k.val,ht⟩
    have hH:=congrFun (sixTauH_meaning x) ⟨k.val,hh⟩
    change sixTauRecord.T[k.val]!.meaning x=_ at hT
    change sixTauRecord.H[k.val]!.meaning x=_ at hH
    simp [ht',hh',padSlots,ht,hh,k.isLt,hw,hwh,hT,hH]
  · have ht':k.val≤12:=by omega
    have hh':¬k.val≤8:=by omega
    have hT:=congrFun (sixTauT_meaning x) ⟨k.val,ht⟩
    change sixTauRecord.T[k.val]!.meaning x=_ at hT
    simp [ht',hh',padSlots,ht,hh,k.isLt,hw,hT]
  · omega
  · have ht':¬k.val≤12:=by omega
    have hh':¬k.val≤8:=by omega
    simp [ht',hh',padSlots,ht,hh,k.isLt]

/-- The exact original order of the seven W and five JD equations.
The small indexing proof below is performed on arbitrary abstract functions
so Lean never compares the entire symbolic graph to each raw residual. -/
def sixOutList {α:Type*} (w j:Nat→α):Array α:=
  (#[11,10,9,7,6,5,3].map w)++(#[11,7,6,5,3].map j)

theorem sixTauRecord_out_order:
    sixTauRecord.out=sixOutList sixTauWraw sixTauJDraw:=by
  rfl

theorem sixOutList_W_zero {g:Array GraphOp} (w j:Nat→Matched g) (x:ℕ→ℝ)
    (hz:∀ i:Fin 12,((sixOutList w j)[i.val]!).meaning x=0)
    (k:Fin 13) (hk:sixWActive k.val): (w k.val).meaning x=0:=by
  rcases hk with h|h|h|h|h|h|h
  · have he:k=11:=Fin.ext h; subst k; simpa [sixOutList] using hz (0:Fin 12)
  · have he:k=10:=Fin.ext h; subst k; simpa [sixOutList] using hz (1:Fin 12)
  · have he:k=9:=Fin.ext h; subst k; simpa [sixOutList] using hz (2:Fin 12)
  · have he:k=7:=Fin.ext h; subst k; simpa [sixOutList] using hz (3:Fin 12)
  · have he:k=6:=Fin.ext h; subst k; simpa [sixOutList] using hz (4:Fin 12)
  · have he:k=5:=Fin.ext h; subst k; simpa [sixOutList] using hz (5:Fin 12)
  · have he:k=3:=Fin.ext h; subst k; simpa [sixOutList] using hz (6:Fin 12)

theorem sixOutList_JD_zero {g:Array GraphOp} (w j:Nat→Matched g) (x:ℕ→ℝ)
    (hz:∀ i:Fin 12,((sixOutList w j)[i.val]!).meaning x=0)
    (k:Fin 21) (hk:sixJDActive k.val): (j k.val).meaning x=0:=by
  rcases hk with h|h|h|h|h
  · have he:k=11:=Fin.ext h; subst k; simpa [sixOutList] using hz (7:Fin 12)
  · have he:k=7:=Fin.ext h; subst k; simpa [sixOutList] using hz (8:Fin 12)
  · have he:k=6:=Fin.ext h; subst k; simpa [sixOutList] using hz (9:Fin 12)
  · have he:k=5:=Fin.ext h; subst k; simpa [sixOutList] using hz (10:Fin 12)
  · have he:k=3:=Fin.ext h; subst k; simpa [sixOutList] using hz (11:Fin 12)

theorem sixTauOutList_zero (x:ℕ→ℝ)
    (hz:∀ i:Fin 12,sixTauActualResidual x i=0):
    ∀ i:Fin 12,((sixOutList sixTauWraw sixTauJDraw)[i.val]!).meaning x=0:=by
  intro i
  rw [←sixTauRecord_out_order,sixTauRecord_out]
  exact hz i

theorem sixTauWraw_zero_from_graph (x:ℕ→ℝ)
    (hz:∀ i:Fin 12,sixTauActualResidual x i=0) (k:Fin 13) (hk:sixWActive k.val):
    (sixTauWraw k.val).meaning x=0:=
  sixOutList_W_zero sixTauWraw sixTauJDraw x (sixTauOutList_zero x hz) k hk

theorem sixTauJDraw_zero_from_graph (x:ℕ→ℝ)
    (hz:∀ i:Fin 12,sixTauActualResidual x i=0) (k:Fin 21) (hk:sixJDActive k.val):
    (sixTauJDraw k.val).meaning x=0:=
  sixOutList_JD_zero sixTauWraw sixTauJDraw x (sixTauOutList_zero x hz) k hk

/-- Genuine graph root -> legal six real multiplication output. Physical
guard equations are precisely the actual translated generator relation,
not a synthetic added hypothesis about any unresolved coefficient. -/
theorem sixTau_graph_root_physical (x:ℕ→ℝ) (R c γ:ℝ)
    (ht:x 11=γ^2*R^3) (hk:x 37= -c*γ^2*R^4)
    (hz:∀ i:Fin 12,sixTauActualResidual x i=0):
    Computes (inputs ℝ) 6 (decodeSlots (evenGenerator R c) (oddGenerator R γ) (sixTauRealY x)):=by
  obtain ⟨h32,h31,h30,h29,h27⟩:=sixTauRealY_top x
  apply sixB_physical_original R c γ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 12)
    (sixTauRealY x) h32 h31 h30 h29 h27
  rw [←ht,←hk]
  change (∀ k:Fin 34,sixWActive k.val→sixTauRealW x k=
    sixW_A (sixTauRealW x)*padSlots (sixTauRealT x) k+
    sixW_C (sixTauRealW x) (sixTauRealT x)*padSlots (sixHvec (x 8) (sixTauZ x)) k) ∧
    (∀ k:Fin 22,sixJDActive k.val→padSlots (sixTauRealF x) k-
      slotConvolution (x 11) (x 37) (sixTauRealJD x).J (sixTauRealJD x).D k=
      (sixTauRealJD x).w*padSlots (sixTauRealT x) k+
      (sixTauRealJD x).wh*padSlots (sixHvec (x 8) (sixTauZ x)) k)
  constructor
  · intro k h
    have hlt:k.val<13:=by unfold sixWActive at h; omega
    have hzero:=sixTauWraw_zero_from_graph x hz ⟨k.val,hlt⟩ h
    rw [sixTauWraw_meaning x ⟨k.val,hlt⟩] at hzero
    linarith
  · intro k h
    have hlt:k.val<21:=by unfold sixJDActive at h; omega
    have hzero:=sixTauJDraw_zero_from_graph x hz ⟨k.val,hlt⟩ h
    rw [sixTauJDraw_meaning x ⟨k.val,hlt⟩] at hzero
    linarith

#print axioms sixTau_graph_root_physical
end
end ChapterSixVolume
