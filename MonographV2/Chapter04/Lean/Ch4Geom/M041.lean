module
public import Ch4Geom.M040
public import Ch4Geom.M003
public import Ch4Geom.M024
public import Ch4Geom.M039
public import Mathlib.Analysis.Calculus.Deriv.Prod

-- Source BGeneralSeamSmoothFifth
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
variable {n:WithTop ℕ∞}
private def SRows (n:WithTop ℕ∞) (z : SeamFifthInput) (F : SeamFifthInput→ℝ[X]) : Prop :=
    ∀ k : ℕ, ContDiffAt ℝ n (fun t=>(F t).coeff k) z
private theorem rnConst (z : SeamFifthInput) (P : ℝ[X]) : SRows n z (fun _=>P) :=
  fun _=>contDiffAt_const
private theorem rnC {z : SeamFifthInput} {f : SeamFifthInput→ℝ} (hf : ContDiffAt ℝ n f z) :
    SRows n z (fun t=>C (f t)) := by
  intro k
  cases k with
  | zero => simpa only [coeff_C_zero] using hf
  | succ k => simpa only [coeff_C_succ] using (contDiffAt_const : ContDiffAt ℝ n (fun _ : SeamFifthInput=>(0:ℝ)) z)
private theorem rnAdd {z : SeamFifthInput} {F G : SeamFifthInput→ℝ[X]} (hF : SRows n z F) (hG : SRows n z G) :
    SRows n z (fun t=>F t+G t) := by intro k; simp only [coeff_add]; exact (hF k).add (hG k)
private theorem rnSub {z : SeamFifthInput} {F G : SeamFifthInput→ℝ[X]} (hF : SRows n z F) (hG : SRows n z G) :
    SRows n z (fun t=>F t-G t) := by intro k; simp only [coeff_sub]; exact (hF k).sub (hG k)
private theorem rnMul {z : SeamFifthInput} {F G : SeamFifthInput→ℝ[X]} (hF : SRows n z F) (hG : SRows n z G) :
    SRows n z (fun t=>F t*G t) := by
  intro k
  simp only [coeff_mul]
  have hsum (s : Finset (ℕ×ℕ)) : ContDiffAt ℝ n (fun z=>∑ ij∈s,(F z).coeff ij.1*(G z).coeff ij.2) z := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using contDiffAt_const
    | @insert ij s hij ih =>
      simp only [Finset.sum_insert hij]
      exact ((hF ij.1).mul (hG ij.2)).add ih
  exact hsum _

private theorem rnH (z : SeamFifthInput) : SRows n z (fun t=>H_drop (prefixCoords t.1)) := by
  intro k
  by_cases hn:k<33
  · change ContDiffAt ℝ n (fun t:SeamFifthInput=>centeredHVec t.1 ⟨k,hn⟩) z
    simp only [centeredHVec_formula]; split_ifs <;> fun_prop
  · have he : (fun t:SeamFifthInput=>(H_drop (prefixCoords t.1)).coeff k)=fun _=>0 := by funext t; exact hasCap_H _ k (by omega)
    rw [he]; exact contDiffAt_const
private theorem rnT (z : SeamFifthInput) : SRows n z (fun t=>T_drop (prefixCoords t.1)) := by
  intro k
  by_cases hn:k<33
  · change ContDiffAt ℝ n (fun t:SeamFifthInput=>centeredTVec t.1 ⟨k,hn⟩) z
    simp only [centeredTVec_formula]; split_ifs <;> fun_prop
  · have he : (fun t:SeamFifthInput=>(T_drop (prefixCoords t.1)).coeff k)=fun _=>0 := by funext t; exact hasCap_T _ k (by omega)
    rw [he]; exact contDiffAt_const
private theorem rnP (z : SeamFifthInput) : SRows n z (fun t=>vecPoly32 t.2) := by
  intro k
  by_cases hn:k<33
  · have he : (fun t:SeamFifthInput=>(vecPoly32 t.2).coeff k)=fun t=>t.2 ⟨k,hn⟩ := by funext t; exact vecPoly32_coeff t.2 ⟨k,hn⟩
    rw [he]; exact (contDiff_apply ℝ (fun _ : Fin 33=>ℝ) ⟨k,hn⟩).contDiffAt.comp z contDiff_snd.contDiffAt
  · have he : (fun t:SeamFifthInput=>(vecPoly32 t.2).coeff k)=fun _=>0 := by funext t; exact vecPoly32_cap _ k (by omega)
    rw [he]; exact contDiffAt_const
private theorem rnE {z : SeamFifthInput} {a b c : SeamFifthInput→ℝ}
    (ha : ContDiffAt ℝ n a z) (hb : ContDiffAt ℝ n b z) (hc : ContDiffAt ℝ n c z) :
    SRows n z (fun t=>eplusPoly (a t) (b t) (c t)) :=
  rnAdd (rnAdd (rnMul (rnC ha) (rnConst (n:=n) z Q_poly)) (rnMul (rnC hb) (rnConst (n:=n) z S_poly)))
    (rnMul (rnC hc) (rnConst (n:=n) z X))

theorem seamFifth_read_smoothAt (z : SeamFifthInput) (hD : (prefixCoords z.1).D0_drop≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seamFifthRho z ∧ ContDiffAt ℝ n seamFifthL z ∧ ContDiffAt ℝ n seamFifthS z ∧
      ContDiffAt ℝ n seamFifthX z ∧ ContDiffAt ℝ n seamFifthV z := by
  let p := fun t:SeamFifthInput=>prefixCoords t.1
  let P := fun t:SeamFifthInput=>vecPoly32 t.2
  let R := fun t=>P t-T_drop (p t)*H_drop (p t)
  let lp := fun t=>genSeamHighLprime (p t) (P t)
  have hR : SRows n z R := rnSub (rnP z) (rnMul (rnT z) (rnH z))
  have hcoord (i : Fin 8) : ContDiffAt ℝ n (fun t:SeamFifthInput=>t.1 i) z :=
    (contDiff_apply ℝ (fun _ : Fin 8=>ℝ) i).contDiffAt.comp z contDiff_fst.contDiffAt
  have hlp : ContDiffAt ℝ n lp z := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    · exact hR 16
    · exact (hR 14).sub ((hcoord 3).mul (hR 16))
    · exact (hR 13).sub ((hcoord 4).mul (hR 16))
  have hlpc (i : Fin 3) : ContDiffAt ℝ n (fun t=>lp t i) z := contDiffAt_pi.mp hlp i
  have hSub := rnSub (rnSub (rnP z) (rnMul (rnT z) (rnH z)))
    (rnMul (rnT z) (rnE (hlpc 0) (hlpc 1) (hlpc 2)))
  have hDen : ContDiff ℝ n (fun t:SeamFifthInput=>(p t).D0_drop) := by
    unfold p prefixCoords PrefixParams.D0_drop PrefixParams.D_guard PrefixParams.delta PrefixParams.eps
    fun_prop
  have hρ : ContDiffAt ℝ n seamFifthRho z := by
    unfold seamFifthRho genSeamRhoRead
    exact (hSub 11).div hDen.contDiffAt hD
  have hk0 : ContDiff ℝ n (fun t:SeamFifthInput=>(![1,(p t).h-(p t).delta,(p t).B-(p t).eps]:Fin 3→ℝ)) := by
    apply contDiff_pi.mpr; intro i; fin_cases i
    · exact contDiff_const
    · change ContDiff ℝ n (fun t:SeamFifthInput=>t.1 0-(t.1 3-t.1 0)); fun_prop
    · change ContDiff ℝ n (fun t:SeamFifthInput=>t.1 1-(t.1 4-t.1 1)); fun_prop
  have hL : ContDiffAt ℝ n seamFifthL z := hlp.sub (hρ.smul hk0.contDiffAt)
  have hLc (i : Fin 3) : ContDiffAt ℝ n (fun t=>seamFifthL t i) z := contDiffAt_pi.mp hL i
  have hLp := rnE (hLc 0) (hLc 1) (hLc 2)
  let A:=fun t=>P t-(T_drop (p t)+C (seamFifthRho t)*H_drop (p t))*(H_drop (p t)+genSeamLpolyRead (p t) (P t))
  have hA : SRows n z A := rnSub (rnP z) (rnMul
    (rnAdd (rnT z) (rnMul (rnC hρ) (rnH z))) (rnAdd (rnH z) hLp))
  have hTail : SRows n z (fun t=>genSeamTailRead (p t) (P t)) :=
    rnSub hA (rnMul (rnC (hA 12)) (rnT z))
  have hs : ContDiffAt ℝ n seamFifthS z := hTail 10
  have hx : ContDiffAt ℝ n seamFifthX z := hTail 9
  have hFinal := rnSub hTail (rnMul (rnE (contDiffAt_const : ContDiffAt ℝ n (fun _ : SeamFifthInput=>(0:ℝ)) z) hs hx) (rnAdd (rnH z) hLp))
  have hv : ContDiffAt ℝ n seamFifthV z := by
    apply contDiffAt_pi.mpr; intro i
    unfold seamFifthV genSeamVRead
    simp only [pi8653_apply]
    exact (hFinal (![6,5,3] i)).sub ((hFinal 8).mul (rnH z (![6,5,3] i)))
  exact ⟨hρ,hL,hs,hx,hv⟩

theorem seamFifth_tau_smoothAt (z : SeamFifthInput) (hD : (prefixCoords z.1).D0_drop≠0)
    (hv : seamFifthV z≠0) (n:WithTop ℕ∞) : ContDiffAt ℝ n seamFifthTau z := by
  obtain ⟨_,hL,_,_,hV⟩:=seamFifth_read_smoothAt z hD n
  let p:=fun t:SeamFifthInput=>prefixCoords t.1
  have hLc (i : Fin 3) : ContDiffAt ℝ n (fun t=>seamFifthL t i) z := contDiffAt_pi.mp hL i
  have hVc (i : Fin 3) : ContDiffAt ℝ n (fun t=>seamFifthV t i) z := contDiffAt_pi.mp hV i
  have hδ : ContDiff ℝ n (fun t:SeamFifthInput=>(p t).delta) := by unfold p prefixCoords PrefixParams.delta; fun_prop
  have hε : ContDiff ℝ n (fun t:SeamFifthInput=>(p t).eps) := by unfold p prefixCoords PrefixParams.eps; fun_prop
  have hL0 : SRows n z (fun t=>L0_drop (p t)) := by
    unfold L0_drop
    exact rnAdd (rnAdd (rnConst (n:=n) z Q_poly) (rnMul (rnC hδ.contDiffAt) (rnConst (n:=n) z S_poly))) (rnMul (rnC hε.contDiffAt) (rnConst (n:=n) z X))
  have hP := rnSub (rnMul (rnAdd (rnH z) (rnE (hLc 0) (hLc 1) (hLc 2))) hL0) (rnT z)
  have hk (i:Fin 3) : ContDiffAt ℝ n (fun t=>K_drop (p t) (genSeamLpolyRead (p t) (vecPoly32 t.2)) i) z := by
    unfold K_drop
    simp only [pi8653_apply]
    exact (hP (![6,5,3] i)).sub ((hP 8).mul (rnH z (![6,5,3] i)))
  have hp : 0<∑ i : Fin 3,(seamFifthV z i)^2 := by
    obtain ⟨i,hi⟩ : ∃ i,seamFifthV z i≠0 := by by_contra h; push Not at h; exact hv (funext h)
    exact Finset.sum_pos' (fun _ _=>sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hNum (i:Fin 3) := (hk i).mul (hVc i)
  have hDen (i:Fin 3) := (hVc i).pow 2
  unfold seamFifthTau genSeamTauRead
  simp only [Fin.sum_univ_three]
  have hp' := hp.ne'
  rw [Fin.sum_univ_three] at hp'
  exact (((hNum 0).add (hNum 1)).add (hNum 2)).div (((hDen 0).add (hDen 1)).add (hDen 2)) hp'

#print axioms seamFifth_read_smoothAt
#print axioms seamFifth_tau_smoothAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source BGeneralSeamSmoothVecProd
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a:E} {n:WithTop ℕ∞}

theorem smoothVecProd {f g:E→E32} (hf:ContDiffAt ℝ n f a) (hg:ContDiffAt ℝ n g a) :
    ContDiffAt ℝ n (fun z=>vecProd32 (f z) (g z)) a := by
  apply contDiffAt_pi.mpr; intro k
  simp only [vecProd32_formula]
  apply smoothFiniteSum; intro i _
  apply smoothFiniteSum; intro j _
  by_cases h:i.val+j.val=k.val
  · simp only [h,ite_true]
    exact (contDiffAt_pi.mp hf i).mul (contDiffAt_pi.mp hg j)
  · simp only [h,ite_false]; exact contDiffAt_const

#print axioms smoothVecProd
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source BGeneralSeamSmoothMovingRead
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a:E} {n:WithTop ℕ∞}

theorem smoothGramAnn {r:ℕ} {G:E→Fin r→E32} {Y:E→E32}
    (hG:ContDiffAt ℝ n G a) (hRank:LinearIndependent ℝ (G a)) (hY:ContDiffAt ℝ n Y a) :
    ContDiffAt ℝ n (fun z=>gramAnn (G z) (Y z)) a := by
  have hcol (i:Fin 33) (j:Fin r) : ContDiffAt ℝ n (fun z=>coeffColumns (G z) i j) a :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hG j) i
  have htr (j:Fin r) (i:Fin 33) : ContDiffAt ℝ n (fun z=>(coeffColumns (G z))ᵀ j i) a := hcol i j
  have hgram (i j:Fin r) : ContDiffAt ℝ n (fun z=>coeffGram (G z) i j) a := smoothMatMul htr hcol i j
  have hInv := smoothMatInv hgram (coeffGram_det_ne hRank)
  have hprod := smoothMatMul (smoothMatMul hcol hInv) htr
  have hAnn (i j:Fin 33) : ContDiffAt ℝ n (fun z=>gramAnnMatrix (G z) i j) a := by
    change ContDiffAt ℝ n (fun z=>(1:Matrix (Fin 33) (Fin 33) ℝ) i j-(coeffColumns (G z)*(coeffGram (G z))⁻¹*(coeffColumns (G z))ᵀ) i j) a
    exact contDiffAt_const.sub (hprod i j)
  apply contDiffAt_pi.mpr; intro i
  change ContDiffAt ℝ n (fun z=>∑ j:Fin 33,gramAnnMatrix (G z) i j*Y z j) a
  exact smoothFiniteSum _ _ (fun j _=>(hAnn i j).mul (contDiffAt_pi.mp hY j))

theorem smoothMovingColumns {s r:ℕ} {G:E→Fin s→E32} {B:E→Fin r→E32} {D:E→E32}
    (hG:ContDiffAt ℝ n G a) (hRank:LinearIndependent ℝ (G a)) (hB:ContDiffAt ℝ n B a) (hD:ContDiffAt ℝ n D a) :
    ContDiffAt ℝ n (fun z=>movingEdgeColumns (G z) (B z) (D z)) a := by
  apply contDiffAt_pi.mpr; intro i
  exact smoothGramAnn hG hRank (smoothVecProd hD (contDiffAt_pi.mp hB i))

theorem smoothMovingRead {s r:ℕ} {G:E→Fin s→E32} {B:E→Fin r→E32} {D Y:E→E32}
    (hG:ContDiffAt ℝ n G a) (hRank:LinearIndependent ℝ (G a)) (hB:ContDiffAt ℝ n B a)
    (hD:ContDiffAt ℝ n D a) (hY:ContDiffAt ℝ n Y a)
    (hRankF:LinearIndependent ℝ (movingEdgeColumns (G a) (B a) (D a))) :
    ContDiffAt ℝ n (fun z=>seamMovingRead (G z,B z,D z,Y z)) a := by
  let F:=fun z=>movingEdgeColumns (G z) (B z) (D z)
  have hF:=smoothMovingColumns hG hRank hB hD
  have hcol (i:Fin 33) (j:Fin r) : ContDiffAt ℝ n (fun z=>coeffColumns (F z) i j) a :=
    contDiffAt_pi.mp (contDiffAt_pi.mp hF j) i
  have htr (j:Fin r) (i:Fin 33) : ContDiffAt ℝ n (fun z=>(coeffColumns (F z))ᵀ j i) a := hcol i j
  have hgram (i j:Fin r) : ContDiffAt ℝ n (fun z=>coeffGram (F z) i j) a := smoothMatMul htr hcol i j
  have hInv:=smoothMatInv hgram (coeffGram_det_ne hRankF)
  have hleft:=smoothMatMul hInv htr
  have htarget := smoothGramAnn hG hRank hY
  apply contDiffAt_pi.mpr; intro i
  change ContDiffAt ℝ n (fun z=>∑ j:Fin 33,edgeLeftInverse (F z) i j*gramAnn (G z) (Y z) j) a
  exact smoothFiniteSum _ _ (fun j _=>(hleft i j).mul (contDiffAt_pi.mp htarget j))

#print axioms smoothMovingRead
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source BGeneralSeamSmoothPack
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
theorem seamPack_smooth {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α] {z : α} {n:WithTop ℕ∞}
    {p : α→Fin 8→ℝ} {r s x τ : α→ℝ} {v : α→Fin 3→ℝ} {u : α→Fin 5→ℝ} {w : α→Fin 4→ℝ}
    (hp : ContDiffAt ℝ n p z) (hr : ContDiffAt ℝ n r z) (hs : ContDiffAt ℝ n s z)
    (hx : ContDiffAt ℝ n x z) (hτ : ContDiffAt ℝ n τ z) (hv : ContDiffAt ℝ n v z)
    (hu : ContDiffAt ℝ n u z) (hw : ContDiffAt ℝ n w z) :
    ContDiffAt ℝ n (fun t=>seamPack (p t) (r t) (s t) (x t) (τ t) (v t) (u t) (w t)) z := by
  apply contDiffAt_pi.mpr; intro i
  fin_cases i
  · change ContDiffAt ℝ n (fun t=>p t 0) z; exact contDiffAt_pi.mp hp 0
  · change ContDiffAt ℝ n (fun t=>p t 1) z; exact contDiffAt_pi.mp hp 1
  · change ContDiffAt ℝ n (fun t=>p t 2) z; exact contDiffAt_pi.mp hp 2
  · change ContDiffAt ℝ n (fun t=>p t 3) z; exact contDiffAt_pi.mp hp 3
  · change ContDiffAt ℝ n (fun t=>p t 4) z; exact contDiffAt_pi.mp hp 4
  · change ContDiffAt ℝ n (fun t=>p t 5) z; exact contDiffAt_pi.mp hp 5
  · change ContDiffAt ℝ n (fun t=>p t 6) z; exact contDiffAt_pi.mp hp 6
  · change ContDiffAt ℝ n (fun t=>p t 7) z; exact contDiffAt_pi.mp hp 7
  · change ContDiffAt ℝ n r z; exact hr
  · change ContDiffAt ℝ n s z; exact hs
  · change ContDiffAt ℝ n x z; exact hx
  · change ContDiffAt ℝ n τ z; exact hτ
  · change ContDiffAt ℝ n (fun t=>v t 0) z; exact contDiffAt_pi.mp hv 0
  · change ContDiffAt ℝ n (fun t=>v t 1) z; exact contDiffAt_pi.mp hv 1
  · change ContDiffAt ℝ n (fun t=>v t 2) z; exact contDiffAt_pi.mp hv 2
  · change ContDiffAt ℝ n (fun t=>u t 0) z; exact contDiffAt_pi.mp hu 0
  · change ContDiffAt ℝ n (fun t=>u t 1) z; exact contDiffAt_pi.mp hu 1
  · change ContDiffAt ℝ n (fun t=>u t 2) z; exact contDiffAt_pi.mp hu 2
  · change ContDiffAt ℝ n (fun t=>u t 3) z; exact contDiffAt_pi.mp hu 3
  · change ContDiffAt ℝ n (fun t=>u t 4) z; exact contDiffAt_pi.mp hu 4
  · change ContDiffAt ℝ n (fun t=>w t 0) z; exact contDiffAt_pi.mp hw 0
  · change ContDiffAt ℝ n (fun t=>w t 1) z; exact contDiffAt_pi.mp hw 1
  · change ContDiffAt ℝ n (fun t=>w t 2) z; exact contDiffAt_pi.mp hw 2
  · change ContDiffAt ℝ n (fun t=>w t 3) z; exact contDiffAt_pi.mp hw 3

theorem seamFifthData_smoothAt (P:Mat33) (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seamFifthData P :=
  (bProjectorPrefixCoords_smoothAt P hd n).prodMk (contDiffAt_pi.mp (bCanonicalBasis_smoothAt P hd n) 6)

theorem seamFifthPack_smoothAt (P : Mat33)
    (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0)
    (hv : seamFifthV (seamFifthData P)≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seamFifthPack P := by
  have hdata:=seamFifthData_smoothAt P hd n
  obtain ⟨hρ,_,hs,hx,hV⟩:=seamFifth_read_smoothAt (seamFifthData P) hD n
  have hτ:=seamFifth_tau_smoothAt (seamFifthData P) hD hv n
  exact seamPack_smooth (bProjectorPrefixCoords_smoothAt P hd n) (hρ.comp P hdata) (hs.comp P hdata)
    (hx.comp P hdata) (hτ.comp P hdata) (hV.comp P hdata) contDiffAt_const contDiffAt_const

theorem seamInverseM_smoothAt (P : Mat33)
    (hd : (pivotBlock8 (shapePiv8 .product20) P).det≠0)
    (hD : (prefixCoords (bProjectorPrefixCoords P)).D0_drop≠0)
    (hv : seamFifthV (seamFifthData P)≠0) (n:WithTop ℕ∞) :
    ContDiffAt ℝ n seamInverseMVec P := by
  have hc:=seamFifthPack_smoothAt P hd hD hv n
  have hp : (seam24Prefix (seamFifthPack P)).D0_drop≠0 := by
    unfold seamFifthPack
    rw [seamPack_prefix]
    exact hD
  exact contDiffAt_pi.mp ((seam24Basis_smooth _ hp n).comp P hc) 6

#print axioms seamInverseM_smoothAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BSeam25Orientation
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Matrix
noncomputable section

/-- The original nontrivial seam coordinate change affects four coordinates;
the other 21 include the free center and unchanged prefix/factor/readout coordinates. -/
abbrev Seam25Index := Fin 21 ⊕ Fin 4

def seam25Core (z:Seam25Index→ℝ) : Seam25Index→ℝ
  | .inl i=>z (.inl i)
  | .inr i=>seamCoordMap (fun j=>z (.inr j)) i

def seam25Base (r:Fin 21→ℝ) (τ:ℝ) (v:Fin 3→ℝ) : Seam25Index→ℝ
  | .inl i=>r i
  | .inr i=>(![τ,v 0,v 1,v 2]:Fin 4→ℝ) i

def seam25CoreJacobian (τ:ℝ) (v:Fin 3→ℝ) : Matrix Seam25Index Seam25Index ℝ :=
  Matrix.fromBlocks 1 0 0 (seamJacobian τ v)

/-- Every entry of the full 25-coordinate core Jacobian, including the free center,
is an actual coordinate derivative. -/
theorem seam25Core_derivative (r:Fin 21→ℝ) {τ:ℝ} (hτ:τ≠0) (v:Fin 3→ℝ) (i j:Seam25Index) :
    HasDerivAt (fun x=>seam25Core (Function.update (seam25Base r τ v) j x) i)
      (seam25CoreJacobian τ v i j) (seam25Base r τ v j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      by_cases hij : i=j
      · subst j
        have he : (fun x=>seam25Core (Function.update (seam25Base r τ v) (Sum.inl i) x) (Sum.inl i))=(id:ℝ→ℝ) := by funext x; simp [seam25Core]
        rw [he]
        simpa [seam25Base,seam25CoreJacobian,Matrix.fromBlocks,Matrix.one_apply] using hasDerivAt_id (r i)
      · simpa [seam25Core,seam25Base,seam25CoreJacobian,Matrix.fromBlocks,Matrix.one_apply,hij] using hasDerivAt_const (r j) (r i)
    | inr j =>
      simpa [seam25Core,seam25Base,seam25CoreJacobian,Matrix.fromBlocks] using hasDerivAt_const ((![τ,v 0,v 1,v 2]:Fin 4→ℝ) j) (r i)
  | inr i =>
    cases j with
    | inl j =>
      simpa [seam25Core,seam25Base,seam25CoreJacobian,Matrix.fromBlocks] using hasDerivAt_const (r j) (seamCoordMap (![τ,v 0,v 1,v 2]:Fin 4→ℝ) i)
    | inr j =>
      have he : (fun x=>seam25Core (Function.update (seam25Base r τ v) (Sum.inr j) x) (Sum.inr i))=
          (fun x=>seamCoordMap (Function.update (![τ,v 0,v 1,v 2]:Fin 4→ℝ) j x) i) := by
        funext x
        change seamCoordMap (fun k=>Function.update (seam25Base r τ v) (Sum.inr j) x (Sum.inr k)) i=seamCoordMap (Function.update (![τ,v 0,v 1,v 2]:Fin 4→ℝ) j x) i
        congr 1
        funext k
        by_cases hk:k=j <;> simp [seam25Base,hk]
      rw [he]
      exact hasDerivAt_seamCoordMap_entries hτ v i j

theorem seam25Core_det {τ:ℝ} (hτ:τ≠0) (v:Fin 3→ℝ) : (seam25CoreJacobian τ v).det= -τ := by
  unfold seam25CoreJacobian
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,det_seamJacobian hτ]

/-- The real 25×25 orientation sign is unchanged by the triangular earlier-coordinate
readout correction, even when its cross derivative block is nonzero. -/
def seam25TriangularJacobian (τ:ℝ) (v:Fin 3→ℝ) (B:Matrix (Fin 21) (Fin 4) ℝ) : Matrix (Fin 25) (Fin 25) ℝ :=
  Matrix.reindex (finSumFinEquiv : Seam25Index ≃ Fin 25) finSumFinEquiv (Matrix.fromBlocks 1 B 0 (seamJacobian τ v))

theorem seam25Triangular_det {τ:ℝ} (hτ:τ≠0) (v:Fin 3→ℝ) (B:Matrix (Fin 21) (Fin 4) ℝ) :
    (seam25TriangularJacobian τ v B).det= -τ := by
  unfold seam25TriangularJacobian
  rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,det_seamJacobian hτ]

/-- The genuine 25-dimensional coordinate transition reverses orientation across its two signs. -/
theorem seam25Triangular_orientation {τ:ℝ} (hτ:0<τ) (v:Fin 3→ℝ) (B₁ B₂:Matrix (Fin 21) (Fin 4) ℝ) :
    (seam25TriangularJacobian τ v B₁).det<0 ∧ 0<(seam25TriangularJacobian (-τ) v B₂).det := by
  rw [seam25Triangular_det hτ.ne' v B₁,seam25Triangular_det (neg_ne_zero.mpr hτ.ne') v B₂,neg_neg]
  exact ⟨neg_lt_zero.mpr hτ,hτ⟩

#print axioms seam25Core_derivative
#print axioms seam25Triangular_orientation
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BGeneralSeamTransitionSmooth
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000

/-- Exact affine low polynomial coefficient map, jointly smooth. -/
theorem smoothEPlusVec {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a:E} {n:WithTop ℕ∞}
    {f g h:E→ℝ} (hf:ContDiffAt ℝ n f a) (hg:ContDiffAt ℝ n g a) (hh:ContDiffAt ℝ n h a) :
    ContDiffAt ℝ n (fun z=>polyToE32 (eplusPoly (f z) (g z) (h z))) a := by
  have he : (fun z=>polyToE32 (eplusPoly (f z) (g z) (h z)))=
    fun z=>f z • polyToE32 Q_poly+g z • polyToE32 S_poly+h z • polyToE32 X := by
    funext z; unfold eplusPoly; simp only [←smul_eq_C_mul,map_add,map_smul]
  rw [he]
  exact ((hf.smul contDiffAt_const).add (hg.smul contDiffAt_const)).add (hh.smul contDiffAt_const)

theorem smoothPolyOf3Vec {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a:E} {n:WithTop ℕ∞}
    {v:E→Fin 3→ℝ} (hv:ContDiffAt ℝ n v a) :
    ContDiffAt ℝ n (fun z=>polyToE32 (polyOf3 (v z))) a := by
  have he : (fun z=>polyToE32 (polyOf3 (v z)))=
    fun z=>v z 0 • polyToE32 (X^6)+v z 1 • polyToE32 (X^5)+v z 2 • polyToE32 (X^3) := by
    funext z; unfold polyOf3; simp only [←smul_eq_C_mul,map_add,map_smul]
  rw [he]
  exact (((contDiffAt_pi.mp hv 0).smul contDiffAt_const).add ((contDiffAt_pi.mp hv 1).smul contDiffAt_const)).add ((contDiffAt_pi.mp hv 2).smul contDiffAt_const)

def seamLiteralShift24 (z:Seam24) : Fin 5→ℝ :=
  seamLiteralShift (seam24Prefix z) (z 8) (z 9) (z 10) (z 11) (seam24V z)

theorem seamLiteralShift24_smoothAt (a:Seam24) (hD:(seam24Prefix a).D0_drop≠0)
    (hτ:a 11≠0) (n:WithTop ℕ∞) : ContDiffAt ℝ n seamLiteralShift24 a := by
  let p:=seam24Prefix
  let L:=fun z:Seam24=>genSeamL (p z) (z 11) (seam24V z)
  let v:=seam24V
  have hp (i:Fin 24) : ContDiffAt ℝ n (fun z:Seam24=>z i) a := (contDiff_apply ℝ (fun _:Fin 24=>ℝ) i).contDiffAt
  have hH : ContDiffAt ℝ n (fun z:Seam24=>polyToE32 (H_drop (p z))) a := by
    change ContDiffAt ℝ n (fun z:Seam24=>seam24Basis z 4) a
    exact contDiffAt_pi.mp (seam24Basis_smooth a hD n) 4
  have hLc := seam24Lcoords_smooth a hD n
  have hL : ContDiffAt ℝ n (fun z:Seam24=>polyToE32 (L z)) a :=
    smoothEPlusVec (contDiffAt_pi.mp hLc 0) (contDiffAt_pi.mp hLc 1) (contDiffAt_pi.mp hLc 2)
  have hL0 : ContDiffAt ℝ n (fun z:Seam24=>polyToE32 (L0_drop (p z))) a := by
    unfold L0_drop
    simp only [←smul_eq_C_mul,map_add,map_smul]
    have hδ:ContDiffAt ℝ n (fun z:Seam24=>(p z).delta) a := by unfold p seam24Prefix PrefixParams.delta; fun_prop
    have hε:ContDiffAt ℝ n (fun z:Seam24=>(p z).eps) a := by unfold p seam24Prefix PrefixParams.eps; fun_prop
    exact (contDiffAt_const.add (hδ.smul contDiffAt_const)).add (hε.smul contDiffAt_const)
  have hv : ContDiffAt ℝ n v a := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    · exact hp 12
    · exact hp 13
    · exact hp 14
  have hprod:=smoothVecProd hL0 (hH.add hL)
  have hdiv : ContDiffAt ℝ n (fun z:Seam24=>1/z 11) a := contDiffAt_const.div (hp 11) hτ
  have hpoly:=smoothPolyOf3Vec hv
  let q:=fun z:Seam24=>seamLiteralM (p z) (z 8) (z 9) (z 10) (z 11) (v z)-genSeamM (p z) (z 8) (z 9) (z 10) (z 11) (v z)
  have he (z:Seam24) : polyToE32 (q z)=(1/z 11) • vecProd32 (polyToE32 (L0_drop (p z))) (polyToE32 (H_drop (p z)+L z))-polyToE32 (polyOf3 (v z)) := by
    have hq : q z=C (1/z 11)*(L0_drop (p z)*(H_drop (p z)+L z))-polyOf3 (v z) := by unfold q seamLiteralM M_B_poly genSeamM M_B_seam_poly L; ring
    have hLc : HasCap 4 (L z) := hasCap_eplus _ _ _
    have hHp : HasCap 32 (H_drop (p z)+L z) := hasCap_mono (by decide : 8≤32) (hasCap_add (hasCap_H _) (hasCap_mono (by decide) hLc))
    rw [hq,map_sub,←smul_eq_C_mul,map_smul,vecProd32_poly _ _ (hasCap_mono (by decide) (hasCap_L0 _)) hHp]
  have hq : ContDiffAt ℝ n (fun z:Seam24=>polyToE32 (q z)) a := by
    have h := (hdiv.smul hprod).sub hpoly
    apply h.congr_of_eventuallyEq
    exact Eventually.of_forall fun z=>by
      change polyToE32 (q z)=(1/z 11) • vecProd32 (polyToE32 (L0_drop (p z))) (polyToE32 (H_drop (p z))+polyToE32 (L z))-polyToE32 (polyOf3 (v z))
      rw [he,map_add]
  apply contDiffAt_pi.mpr; intro i; fin_cases i
  · exact contDiffAt_pi.mp hq 1
  · exact contDiffAt_pi.mp hq 2
  · exact contDiffAt_pi.mp hq 4
  · exact contDiffAt_pi.mp hq 8
  · exact contDiffAt_pi.mp hq 12

#print axioms seamLiteralShift24_smoothAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source BGeneralSeamFullTransitionData
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

abbrev SeamTransitionCore := Fin 16 ⊕ Fin 4
abbrev SeamTransitionIndex := SeamTransitionCore ⊕ Fin 5
abbrev SeamTransitionSpace := SeamTransitionIndex→ℝ

def transR (z:SeamTransitionSpace) (i:Fin 16) : ℝ := z (.inl (.inl i))
def transC (z:SeamTransitionSpace) (i:Fin 4) : ℝ := z (.inl (.inr i))
def transV (z:SeamTransitionSpace) : Fin 3→ℝ := ![transC z 1,transC z 2,transC z 3]
def transU (z:SeamTransitionSpace) : Fin 5→ℝ := fun i=>z (.inr i)
def transEarlier (z:SeamTransitionSpace) : Seam24 :=
  seamPack ![transR z 1,transR z 2,transR z 3,transR z 4,transR z 5,transR z 6,transR z 7,transR z 8]
    (transR z 9) (transR z 10) (transR z 11) (transC z 0) (transV z) 0
    ![transR z 12,transR z 13,transR z 14,transR z 15]

def transActualShift (z:SeamTransitionSpace) : Fin 5→ℝ := seamLiteralShift24 (transEarlier z)
def actualSeamTransition (z:SeamTransitionSpace) : SeamTransitionSpace
  | .inl (.inl i)=>transR z i
  | .inl (.inr i)=>seamCoordMap (transC z) i
  | .inr i=>transU z i-transActualShift z i

theorem transEarlier_smooth (a:SeamTransitionSpace) : ContDiffAt ℝ 1 transEarlier a := by
  have hr (i:Fin 16) : ContDiffAt ℝ 1 (fun z:SeamTransitionSpace=>transR z i) a := (contDiff_apply ℝ (fun _:SeamTransitionIndex=>ℝ) (.inl (.inl i))).contDiffAt
  have hc (i:Fin 4) : ContDiffAt ℝ 1 (fun z:SeamTransitionSpace=>transC z i) a := (contDiff_apply ℝ (fun _:SeamTransitionIndex=>ℝ) (.inl (.inr i))).contDiffAt
  have hp : ContDiffAt ℝ 1 (fun z:SeamTransitionSpace=>![transR z 1,transR z 2,transR z 3,transR z 4,transR z 5,transR z 6,transR z 7,transR z 8]) a := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i
    · exact hr 1
    · exact hr 2
    · exact hr 3
    · exact hr 4
    · exact hr 5
    · exact hr 6
    · exact hr 7
    · exact hr 8
  have hv : ContDiffAt ℝ 1 transV a := by apply contDiffAt_pi.mpr; intro i; fin_cases i <;> first | exact hc 1 | exact hc 2 | exact hc 3
  have hw : ContDiffAt ℝ 1 (fun z:SeamTransitionSpace=>![transR z 12,transR z 13,transR z 14,transR z 15]) a := by
    apply contDiffAt_pi.mpr; intro i; fin_cases i <;> first | exact hr 12 | exact hr 13 | exact hr 14 | exact hr 15
  exact seamPack_smooth hp (hr 9) (hr 10) (hr 11) (hc 0) hv contDiffAt_const hw

theorem transActualShift_smooth (z:SeamTransitionSpace) (hD:(seam24Prefix (transEarlier z)).D0_drop≠0)
    (hτ:transC z 0≠0) : ContDiffAt ℝ 1 transActualShift z :=
  (seamLiteralShift24_smoothAt (transEarlier z) hD hτ 1).comp z (transEarlier_smooth z)

lemma transEarlier_update_last (z:SeamTransitionSpace) (j:Fin 5) (t:ℝ) :
    transEarlier (Function.update z (.inr j) t)=transEarlier z := by
  unfold transEarlier transR transC transV
  simp [transC]

lemma transActualShift_update_last (z:SeamTransitionSpace) (j:Fin 5) (t:ℝ) :
    transActualShift (Function.update z (.inr j) t)=transActualShift z := by
  unfold transActualShift
  rw [transEarlier_update_last]

lemma transUpdate_smooth (z:SeamTransitionSpace) (j:SeamTransitionIndex) :
    ContDiff ℝ 1 (fun t:ℝ=>Function.update z j t) := by
  apply contDiff_pi.mpr; intro i
  by_cases hi:i=j
  · subst i
    have he : (fun t : ℝ => Function.update z j t j) = (id : ℝ→ℝ) := by funext t; simp
    rw [he]
    exact contDiff_id
  · simpa only [Function.update_of_ne hi] using (contDiff_const : ContDiff ℝ 1 (fun _:ℝ=>z i))

def transCross (z:SeamTransitionSpace) : Matrix (Fin 5) SeamTransitionCore ℝ :=
  fun i j=>deriv (fun t=>actualSeamTransition (Function.update z (.inl j) t) (.inr i)) (z (.inl j))

def actualSeamTransitionJacobian (z:SeamTransitionSpace) : Matrix SeamTransitionIndex SeamTransitionIndex ℝ :=
  Matrix.fromBlocks (Matrix.fromBlocks 1 0 0 (seamJacobian (transC z 0) (transV z))) 0 (transCross z) 1

theorem actualSeamTransition_det (z:SeamTransitionSpace) (hτ:transC z 0≠0) :
    (actualSeamTransitionJacobian z).det= -transC z 0 := by
  unfold actualSeamTransitionJacobian
  rw [Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,mul_one,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul,det_seamJacobian hτ]

#print axioms actualSeamTransition_det
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7

-- Source BGeneralSeamFullTransitionLower
section PhysicalPart8
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

theorem actualSeamTransition_lower_entries (z:SeamTransitionSpace) (hD:(seam24Prefix (transEarlier z)).D0_drop≠0)
    (hτ:transC z 0≠0) (i:Fin 5) (j:SeamTransitionIndex) :
    HasDerivAt (fun t=>actualSeamTransition (Function.update z j t) (.inr i))
      (actualSeamTransitionJacobian z (.inr i) j) (z j) := by
  cases j with
  | inl j =>
    have hup : ContDiffAt ℝ 1 (fun t:ℝ=>Function.update z (.inl j) t) (z (.inl j)) := (transUpdate_smooth z (.inl j)).contDiffAt
    have hbase : Function.update z (.inl j) (z (.inl j))=z := by funext k; by_cases hk:k=.inl j <;> simp [hk]
    have hs : ContDiffAt ℝ 1 transActualShift (Function.update z (.inl j) (z (.inl j))) := by rw [hbase]; exact transActualShift_smooth z hD hτ
    have hc := contDiffAt_pi.mp (hs.comp (z (.inl j)) hup) i
    have hu : (fun t=>actualSeamTransition (Function.update z (.inl j) t) (.inr i))=(fun t=>z (.inr i)-transActualShift (Function.update z (.inl j) t) i) := by funext t; simp [actualSeamTransition,transU]
    have hcd : ContDiffAt ℝ 1 (fun t=>actualSeamTransition (Function.update z (.inl j) t) (.inr i)) (z (.inl j)) := by rw [hu]; exact contDiffAt_const.sub hc
    change HasDerivAt _ (deriv _ _) _
    exact (hcd.differentiableAt (by norm_num)).hasDerivAt
  | inr j =>
    by_cases hij:i=j
    · subst j
      have hu : (fun t=>actualSeamTransition (Function.update z (.inr i) t) (.inr i))=(fun t=>t-transActualShift z i) := by funext t; simp [actualSeamTransition,transU,transActualShift_update_last]
      change HasDerivAt _ ((1:Matrix (Fin 5) (Fin 5) ℝ) i i) _
      rw [hu,Matrix.one_apply_eq]
      exact (hasDerivAt_id _).sub_const _
    · have hu : (fun t=>actualSeamTransition (Function.update z (.inr j) t) (.inr i))=(fun _=>transU z i-transActualShift z i) := by funext t; simp [actualSeamTransition,transU,transActualShift_update_last,hij]
      change HasDerivAt _ ((1:Matrix (Fin 5) (Fin 5) ℝ) i j) _
      rw [hu,Matrix.one_apply_ne hij]
      exact hasDerivAt_const _ _

#print axioms actualSeamTransition_lower_entries
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart8

-- Source BGeneralSeamFullTransitionUpper
section PhysicalPart9
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 3000

theorem actualSeamTransition_upper_entries (z:SeamTransitionSpace) (_hD:(seam24Prefix (transEarlier z)).D0_drop≠0)
    (hτ:transC z 0≠0) (i:SeamTransitionCore) (j:SeamTransitionIndex) :
    HasDerivAt (fun t=>actualSeamTransition (Function.update z j t) (.inl i))
      (actualSeamTransitionJacobian z (.inl i) j) (z j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        by_cases hij:i=j
        · subst j
          have he:(fun t:ℝ=>actualSeamTransition (Function.update z (.inl (.inl i)) t) (.inl (.inl i)))=(id:ℝ→ℝ):=by
            funext t
            simp [actualSeamTransition,transR]
          rw [he]
          rw [show actualSeamTransitionJacobian z (.inl (.inl i)) (.inl (.inl i))=1 from by
            simp [actualSeamTransitionJacobian,Matrix.fromBlocks]]
          exact hasDerivAt_id _
        · simpa [actualSeamTransition,transR,actualSeamTransitionJacobian,Matrix.fromBlocks,Matrix.one_apply,hij] using hasDerivAt_const (z (.inl (.inl j))) (z (.inl (.inl i)))
      | inr j => simpa [actualSeamTransition,transR,actualSeamTransitionJacobian,Matrix.fromBlocks] using hasDerivAt_const (z (.inl (.inr j))) (transR z i)
    | inr j => simpa [actualSeamTransition,transR,actualSeamTransitionJacobian,Matrix.fromBlocks] using hasDerivAt_const (z (.inr j)) (transR z i)
  | inr i =>
    cases j with
    | inl j =>
      cases j with
      | inl j =>
        have he : (fun t=>transC (Function.update z (.inl (.inl j)) t))=fun _=>transC z := by funext t k; simp [transC]
        change HasDerivAt (fun t=>seamCoordMap (transC (Function.update z (.inl (.inl j)) t)) i) 0 _
        have hu : (fun t=>seamCoordMap (transC (Function.update z (.inl (.inl j)) t)) i)=(fun _=>seamCoordMap (transC z) i) := by funext t; rw [congrFun he t]
        rw [hu]; exact hasDerivAt_const _ _
      | inr j =>
        have he : (fun t=>transC (Function.update z (.inl (.inr j)) t))=fun t=>Function.update (transC z) j t := by funext t k; by_cases hk:k=j <;> simp [transC,hk]
        have hv : transC z=![transC z 0,(transV z) 0,(transV z) 1,(transV z) 2] := by ext k; fin_cases k <;> rfl
        change HasDerivAt (fun t=>seamCoordMap (transC (Function.update z (.inl (.inr j)) t)) i) (seamJacobian (transC z 0) (transV z) i j) (transC z j)
        have hu : (fun t=>seamCoordMap (transC (Function.update z (.inl (.inr j)) t)) i)=(fun t=>seamCoordMap (Function.update (transC z) j t) i) := by funext t; rw [congrFun he t]
        rw [hu]
        have hd:=hasDerivAt_seamCoordMap_entries hτ (transV z) i j
        rw [←hv] at hd
        exact hd
    | inr j =>
      have he : (fun t=>seamCoordMap (transC (Function.update z (.inr j) t)) i)=(fun _=>seamCoordMap (transC z) i) := by funext t; congr 1
      change HasDerivAt (fun t=>seamCoordMap (transC (Function.update z (.inr j) t)) i) 0 _
      rw [he]; exact hasDerivAt_const _ _
#print axioms actualSeamTransition_upper_entries
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart9

-- Source BGeneralSeamActualFrechetOrientation
section PhysicalPart10
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set Matrix Filter Topology
noncomputable section

/-- The actual full twenty-five-coordinate transition, including the
literal U-shift, is genuinely differentiable, not only coordinatewise. -/
theorem actualSeamTransition_smoothAt (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0) :
    ContDiffAt ℝ 1 actualSeamTransition z := by
  have hR(i:Fin 16):ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>transR w i) z :=
    (contDiff_apply ℝ (fun _:SeamTransitionIndex=>ℝ) (.inl (.inl i))).contDiffAt
  have hC(i:Fin 4):ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>transC w i) z :=
    (contDiff_apply ℝ (fun _:SeamTransitionIndex=>ℝ) (.inl (.inr i))).contDiffAt
  have hU(i:Fin 5):ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>transU w i) z :=
    (contDiff_apply ℝ (fun _:SeamTransitionIndex=>ℝ) (.inr i)).contDiffAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | inl i =>
    cases i with
    | inl i => exact hR i
    | inr i =>
      fin_cases i
      · change ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>1/transC w 0) z
        exact contDiffAt_const.div (hC 0) hτ
      · change ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>transC w 0*transC w 1) z
        exact (hC 0).mul (hC 1)
      · change ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>transC w 0*transC w 2) z
        exact (hC 0).mul (hC 2)
      · change ContDiffAt ℝ 1 (fun w:SeamTransitionSpace=>transC w 0*transC w 3) z
        exact (hC 0).mul (hC 3)
  | inr i =>
    exact (hU i).sub (contDiffAt_pi.mp (transActualShift_smooth z hD hτ) i)

/-- Coordinate matrix of the actual Fréchet derivative, not a formal
matrix defined from independent symbolic partials. -/
def actualSeamFrechetMatrix (z:SeamTransitionSpace) : Matrix SeamTransitionIndex SeamTransitionIndex ℝ :=
  fun i j=>fderiv ℝ actualSeamTransition z (Pi.single j 1) i

theorem actualSeamFrechetMatrix_eq (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0) :
    actualSeamFrechetMatrix z=actualSeamTransitionJacobian z := by
  have hd:HasFDerivAt actualSeamTransition (fderiv ℝ actualSeamTransition z) z:=
    ((actualSeamTransition_smoothAt z hD hτ).differentiableAt (by norm_num)).hasFDerivAt
  ext i j
  have hdc := hasFDerivAt_pi'.mp hd i
  have he : z=Function.update z j (z j) := by
    funext k
    by_cases hk:k=j <;> simp [hk]
  have hup:HasDerivAt (Function.update z j) (Pi.single j (1:ℝ)) (z j):=by
    apply hasDerivAt_pi.mpr
    intro k
    by_cases hk:k=j
    · subst k
      have hfun:(fun t:ℝ=>Function.update z j t j)=(id:ℝ→ℝ):=by funext t;simp
      rw [hfun,Pi.single_eq_same]
      exact hasDerivAt_id _
    · have hfun:(fun t:ℝ=>Function.update z j t k)=(fun _=>z k):=by
        funext t; simp [Function.update_of_ne hk]
      rw [hfun,Pi.single_eq_of_ne hk]
      exact hasDerivAt_const _ _
  have hcalc:=hdc.comp_hasDerivAt_of_eq (z j) hup he
  change HasDerivAt (fun t=>actualSeamTransition (Function.update z j t) i)
    (actualSeamFrechetMatrix z i j) (z j) at hcalc
  cases i with
  | inl i => exact hcalc.unique (actualSeamTransition_upper_entries z hD hτ i j)
  | inr i => exact hcalc.unique (actualSeamTransition_lower_entries z hD hτ i j)

theorem actualSeamFrechet_orientation (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0) :
    (actualSeamFrechetMatrix z).det= -transC z 0 := by
  rw [actualSeamFrechetMatrix_eq z hD hτ,actualSeamTransition_det z hτ]

/-- Genuine physical projectors in the two original coordinate orderings,
including the actual free center, with no artificial replacement variables. -/
def seamTransitionPhysical (z:SeamTransitionSpace) : Mat33 :=
  affineSpaceProj (-transR z 0)
    (genSeamProj (seam24Prefix (transEarlier z)) (transR z 9) (transR z 10) (transR z 11)
      (transC z 0) (transV z) (transU z) ![transR z 12,transR z 13,transR z 14,transR z 15])

def finiteTransitionPhysical (z:SeamTransitionSpace) : Mat33 :=
  affineSpaceProj (-transR z 0)
    (bFixedPrefixProj (seam24Prefix (transEarlier z))
      (![transR z 9,transC z 0,transR z 10,transR z 11],transV z,transU z,
        ![transR z 12,transR z 13,transR z 14,transR z 15]))

/-- The full map whose Fréchet determinant was calculated above is exactly
the coordinate change of the physical finite and seam projectors. -/
theorem actualSeamTransition_physical_eq (z:SeamTransitionSpace)
    (hD:(seam24Prefix (transEarlier z)).D0_drop≠0) (hτ:transC z 0≠0) :
    finiteTransitionPhysical (actualSeamTransition z)=seamTransitionPhysical z := by
  have hR(i:Fin 16):transR (actualSeamTransition z) i=transR z i:=rfl
  have hp:seam24Prefix (transEarlier (actualSeamTransition z))=seam24Prefix (transEarlier z):=by
    unfold transEarlier
    simp only [seamPack_prefix,hR]
  have hc:transC (actualSeamTransition z) 0=1/transC z 0:=rfl
  have hv:transV (actualSeamTransition z)=transC z 0 • transV z:=by
    funext i
    fin_cases i <;> rfl
  have hs:transActualShift z=seamLiteralShift (seam24Prefix (transEarlier z))
      (transR z 9) (transR z 10) (transR z 11) (transC z 0) (transV z):=by
    unfold transActualShift seamLiteralShift24
    rw [show transEarlier z 8=transR z 9 from rfl,
      show transEarlier z 9=transR z 10 from rfl,
      show transEarlier z 10=transR z 11 from rfl,
      show transEarlier z 11=transC z 0 from rfl,
      show seam24V (transEarlier z)=transV z from by unfold transEarlier; rw [seamPack_v]]
  have hu:transU (actualSeamTransition z)=
      seamLiteralU (seam24Prefix (transEarlier z)) (transR z 9) (transR z 10) (transR z 11)
        (transC z 0) (transV z) (transU z):=by
    change transU z-transActualShift z=_
    rw [hs]
    rfl
  unfold finiteTransitionPhysical seamTransitionPhysical
  rw [hp,hc,hv,hu]
  simp only [hR]
  rw [genSeamProj_eq_finiteReturn _ hD _ _ _ _ hτ _ _ _]

#print axioms actualSeamTransition_physical_eq

#print axioms actualSeamTransition_smoothAt
#print axioms actualSeamFrechetMatrix_eq
#print axioms actualSeamFrechet_orientation
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart10
