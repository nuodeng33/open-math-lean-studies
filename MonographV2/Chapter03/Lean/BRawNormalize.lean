import BRawAction
open Polynomial
namespace MultiplicationBudget.BRawRing
open OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000
variable {K : Type} [CommRing K] [Nontrivial K] [Algebra ℚ K]

def unpack (w : Slots K) : Rest K × K × K :=
  (![w 1,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 11,w 12,w 13,w 14,w 15,w 16,w 17,w 18,w 19,w 20,w 21,w 22,w 23,w 24,w 25,w 26,w 27,w 28,w 29,w 30,w 31],w 10,w 9)
def sourceSlots (x:AffineB.Labels K) : Slots K :=
  assemble (AffineB.params x).1 (AffineB.params x).2.1 (AffineB.params x).2.2
def centeredRead (w:Slots K) : AffineB.Labels K := AffineB.slots (unpack w)
omit [Nontrivial K] [Algebra ℚ K] in
lemma centeredRead_slots (x:AffineB.Labels K) : centeredRead (sourceSlots x)=x := by
  have h (u:Rest K×K×K):unpack (assemble u.1 u.2.1 u.2.2)=u := by
    refine Prod.ext ?_ rfl
    funext i;fin_cases i <;> rfl
  rw [centeredRead,sourceSlots,h,AffineB.slots_params]
omit [Nontrivial K] [Algebra ℚ K] in
lemma sourceSlots_read (w:Slots K) (hg:w 0=0) (hl:w 32=1) : sourceSlots (centeredRead w)=w := by
  rw [sourceSlots,centeredRead,AffineB.params_slots]
  funext i
  fin_cases i <;> first | rfl | exact hg.symm | exact hl.symm

omit [Nontrivial K] in
lemma eighth_zero {v:K} (h:8*v=0) : v=0 := by
  apply BRowBridge.two_mul_eq_zero
  apply BRowBridge.two_mul_eq_zero
  apply BRowBridge.two_mul_eq_zero
  linear_combination h

lemma centered_raw_slots {q:K[X]} (hq:Centered q 32) (w:Slots K) (hw:raw w=q) :
    w 0=0 ∧ w 32=1 := by
  have h:=raw_top w
  rw [hw,hq.top,hq.prev (by decide)] at h
  have hlead:=h.1.symm
  rw [hlead,one_mul] at h
  exact ⟨eighth_zero h.2.symm,hlead⟩

def centeredFiber {q:K[X]} (hq:Centered q 32) :
    Solutions q ≃ {x:AffineB.Labels K // AffineB.source x=q} where
  toFun w:=⟨centeredRead w.val,by
    obtain ⟨hg,hl⟩:=centered_raw_slots hq w.val w.property
    rw [←BOrderedRing.centered_raw_value,←sourceSlots,sourceSlots_read _ hg hl]
    exact w.property⟩
  invFun x:=⟨sourceSlots x.val,by
    unfold sourceSlots
    rw [BOrderedRing.centered_raw_value]
    exact x.property⟩
  left_inv w:=Subtype.ext (sourceSlots_read _ (centered_raw_slots hq _ w.property).1 (centered_raw_slots hq _ w.property).2)
  right_inv x:=Subtype.ext (centeredRead_slots _)

def thirtySecond (v:K) : K := algebraMap ℚ K (1/32)*v
omit [Nontrivial K] in
lemma thirtyTwo_thirtySecond (v:K) : 32*thirtySecond v=v := by
  unfold thirtySecond
  have h : (32:K)*algebraMap ℚ K (1/32)=1 := by rw [←map_ofNat (algebraMap ℚ K) 32,←map_mul];norm_num
  rw [←mul_assoc,h,one_mul]

def offset (p:K[X]) (j:K) : K := -thirtySecond (p.coeff 31*j)
def normalized (p:K[X]) (j:K) : K[X] := j • taylor (offset p j) p

omit [Nontrivial K] [Algebra ℚ K] in
lemma top_pair {p:K[X]} {d:ℕ} (hp : p.natDegree ≤ d+1) (u : K) :
    (taylor u p).coeff (d+1) = p.coeff (d+1) ∧
    (taylor u p).coeff d = p.coeff d + (↑d+1)*p.coeff (d+1)*u := by
  have h₁ : hasseDeriv (d+1) p = C (p.coeff (d+1)) := by
    ext j
    rw [hasseDeriv_coeff,coeff_C]
    by_cases h : j = 0
    · simp [h]
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+(d+1) by omega)]
    simp [h]
  have h₂ : hasseDeriv d p = C (p.coeff d) + C ((↑d+1)*p.coeff (d+1))*X := by
    ext j
    rw [hasseDeriv_coeff,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    by_cases h : j = 0
    · simp [h]
    by_cases h' : j = 1
    · subst j
      rw [add_comm 1 d,← Nat.choose_symm (show d ≤ d+1 by omega),show d+1-d=1 by omega]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < j+d by omega)]
    simp [h,h']
  simp [taylor_coeff,h₁,h₂]

omit [Nontrivial K] [Algebra ℚ K] in
lemma top32 {p:K[X]} (hp:p.natDegree≤32) (u:K) :
    (taylor u p).coeff 32=p.coeff 32 ∧ (taylor u p).coeff 31=p.coeff 31+32*p.coeff 32*u := by
  convert top_pair (d:=31) hp u using 3
  norm_num

theorem normalized_centered {p:K[X]} (hd:p.natDegree≤32) (j:K) (hj:p.coeff 32*j=1) :
    Centered (normalized p j) 32 := by
  obtain ⟨ht,hs⟩:=top32 hd (offset p j)
  have hi : (normalized p j).coeff 32 = 1 := by
    rw [normalized,smul_eq_C_mul,coeff_C_mul,ht,mul_comm,hj]
  have h : (normalized p j).natDegree=32 := le_antisymm
    ((natDegree_smul_le ..).trans ((natDegree_taylor ..).trans_le hd))
    (le_natDegree_of_ne_zero (hi.trans_ne one_ne_zero))
  refine ⟨by rw [Monic.def,←coeff_natDegree,h,hi],h,?_⟩
  rw [nextCoeff_of_natDegree_pos (by omega : 0<(normalized p j).natDegree),h,normalized,smul_eq_C_mul,
    coeff_C_mul,hs,offset]
  have hzero : 32*thirtySecond (p.coeff 31*j)=p.coeff 31*j := thirtyTwo_thirtySecond _
  calc
    _ = j*(p.coeff 31-p.coeff 32*(32*thirtySecond (p.coeff 31*j))) := by ring
    _ = j*(p.coeff 31-(p.coeff 32*j)*p.coeff 31) := by rw [hzero];ring
    _ = 0 := by rw [hj];ring

def fullRawFiber (p:K[X]) (hd:p.natDegree≤32) (j:K) (hj:p.coeff 32*j=1) :
    Solutions p ≃ {x:AffineB.Labels K // AffineB.source x=normalized p j} :=
  (matchFiber p (offset p j) j (p.coeff 32) (by rw [mul_comm,hj])).trans
    (centeredFiber (normalized_centered hd j hj))

/-- Original uncentered raw program fiber, on the exact original
leading-coefficient and centered guard localization, in every nontrivial
commutative rational algebra. -/
def fullAffineFiberLocalized (p:K[X]) (hd:p.natDegree≤32) (j:K) (hj:p.coeff 32*j=1) :
    {w:Solutions p×K // AffineB.sourceGuard ((fullRawFiber p hd j hj) w.1).val*w.2=1} ≃
    {z:AffineB.Labels K×K // AffineB.h z.1*z.2=1 ∧ AffineB.F z.1=normalized p j} where
  toFun w :=
    let x := (fullRawFiber p hd j hj) w.val.1
    BOrderedRing.centeredFiberLocalized (normalized p j) ⟨(x.val,w.val.2),w.property,x.property⟩
  invFun z :=
    let x := (BOrderedRing.centeredFiberLocalized (normalized p j)).symm z
    ⟨((fullRawFiber p hd j hj).symm ⟨x.val.1,x.property.2⟩,x.val.2),by
      rw [Equiv.apply_symm_apply];exact x.property.1⟩
  left_inv w := by
    apply Subtype.ext
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact Prod.ext ((fullRawFiber p hd j hj).symm_apply_apply w.val.1) rfl
  right_inv z := by
    dsimp only
    apply (BOrderedRing.centeredFiberLocalized (normalized p j)).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val ((fullRawFiber p hd j hj).apply_symm_apply
        ⟨((BOrderedRing.centeredFiberLocalized (normalized p j)).symm z).val.1,
          ((BOrderedRing.centeredFiberLocalized (normalized p j)).symm z).property.2⟩)
    · rfl

#print axioms fullRawFiber
#print axioms fullAffineFiberLocalized
end
end MultiplicationBudget.BRawRing
