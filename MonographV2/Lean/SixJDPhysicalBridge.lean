import SixJDRecurrence
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

theorem decode_update_slot {n:ℕ} (Z U:P) (a:Fin n→ℝ) (j:Fin n) (r:ℝ):
    decodeSlots Z U (Function.update a j r)=decodeSlots Z U a+(r-a j)•slotBasis Z U j.val := by
  have h:Function.update a j r=a+slotDelta j (r-a j):=by
    funext i
    by_cases hi:i=j
    · subst i; simp [slotDelta]
    · simp [slotDelta,hi]
  rw [h,decodeSlots_add]
  congr 1
  convert decode_single_slot Z U j (r-a j) using 1
  congr 1
  funext i
  simp [slotDelta,show i=j↔i.val=j.val from ⟨fun h=>congrArg Fin.val h,Fin.ext⟩]

theorem six_free_update_mem {n:ℕ} (Z U H T:P) (a:Fin n→ℝ) (j:Fin n) (r:ℝ)
    (hj:freeSlot j.val)
    (ha:decodeSlots Z U a∈extend (extend (freeSpan Z U) H) T):
    decodeSlots Z U (Function.update a j r)∈extend (extend (freeSpan Z U) H) T := by
  rw [decode_update_slot]
  exact Submodule.add_mem _ ha (Submodule.smul_mem _ _ (extend_old (extend_old (freeSlot_mem Z U _ hj))))

def sixJDActive (k:ℕ):Prop:=k=11∨k=7∨k=6∨k=5∨k=3

/-- The full middle residual of the original six-product equations.
The five high compatibility and seven pivot identities are mathematical
identities, not extra root checks. Only original five low equations
remain as premises. -/
theorem sixJD_mem_original (Z U:P) (tau kap:ℝ) (F:Fin 21→ℝ) (T:Fin 13→ℝ)
    (H:Fin 9→ℝ) (L:Fin 5→ℝ) (q s:ℝ)
    (hu:U^2=tau•Z+kap•(1:P)) (ht:T 12=1) (hh:H 8=1)
    (hhigh:∀ k:Fin 21,k.val=20∨k.val=19∨k.val=18∨k.val=17∨k.val=15 →
      F k=slotConvolution tau kap (sixJD tau kap F T H L q s).J (sixJD tau kap F T H L q s).D ⟨k.val,by omega⟩)
    (heq:let R:=sixJD tau kap F T H L q s
      ∀ k:Fin 22,sixJDActive k.val→padSlots F k-slotConvolution tau kap R.J R.D k=R.w*padSlots T k+R.wh*padSlots H k) :
    let R:=sixJD tau kap F T H L q s
    decodeSlots Z U F-decodeSlots Z U R.J*decodeSlots Z U R.D
      ∈extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T) := by
  let R:=sixJD tau kap F T H L q s
  let W:Fin 22→ℝ:=padSlots F-slotConvolution tau kap R.J R.D
  have hw:decodeSlots Z U W=decodeSlots Z U F-decodeSlots Z U R.J*decodeSlots Z U R.D:=by
    unfold W
    rw [decodeSlots_sub,decode_padSlots (by decide:21≤22),decode_convolution Z U tau kap R.J R.D hu]
  have hp:=sixJD_pivots tau kap F T H L q s ht hh
  have he:∀ k:Fin 22,¬freeSlot k.val→ W k=R.w*padSlots T k+R.wh*padSlots H k:=by
    intro k hk
    by_cases h21:k.val=21
    · have he:k=21:=Fin.ext h21
      subst k
      unfold W
      simp only [Pi.sub_apply,padSlots]
      rw [slotConvolution_above tau kap R.J R.D _ (by decide)]
      norm_num
    · by_cases hhg:k.val=20∨k.val=19∨k.val=18∨k.val=17∨k.val=15
      · have hlt:k.val<21:=by omega
        unfold W
        simp [Pi.sub_apply,padSlots,hlt,show ¬k.val<13 by omega,show ¬k.val<9 by omega]
        exact sub_eq_zero.mpr (hhigh ⟨k.val,hlt⟩ hhg)
      · by_cases hpi:k.val=16∨k.val=14∨k.val=13∨k.val=12∨k.val=10∨k.val=9∨k.val=8
        · exact hp k hpi
        · exact heq k (by unfold sixJDActive; unfold freeSlot at hk; omega)
  have hm:=residualSpan_of_slots Z U (decodeSlots Z U H) (decodeSlots Z U T)
    W (padSlots (m:=22) H) (padSlots (m:=22) T) R.w R.wh
    (decode_padSlots (by decide) Z U H) (decode_padSlots (by decide) Z U T) he
  rw [hw] at hm
  exact hm

/-- J and D are formed entirely within the four-product span:
T,qL,pH plus free slots in J, and H,sL plus free slots in D. -/
theorem sixJD_members (Z U:P) (tau kap:ℝ) (F:Fin 21→ℝ) (T:Fin 13→ℝ)
    (H:Fin 9→ℝ) (L:Fin 5→ℝ) (q s:ℝ)
    (hL:decodeSlots Z U L∈freeSpan Z U) :
    let R:=sixJD tau kap F T H L q s
    let V:=extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T)
    decodeSlots Z U R.J∈V ∧ decodeSlots Z U R.D∈V := by
  let V:=extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T)
  have hT:decodeSlots Z U T∈V:=extend_new _ _
  have hH:decodeSlots Z U H∈V:=extend_old (extend_new _ _)
  have hL':decodeSlots Z U L∈V:=extend_old (extend_old hL)
  let J0:=T+q•padSlots (m:=13) L
  let D0:=H+s•padSlots (m:=9) L
  have hJ0:decodeSlots Z U J0∈V:=by
    unfold J0; rw [decodeSlots_add,decodeSlots_smul,decode_padSlots (by decide:5≤13)]
    exact V.add_mem hT (V.smul_mem q hL')
  have hD0:decodeSlots Z U D0∈V:=by
    unfold D0; rw [decodeSlots_add,decodeSlots_smul,decode_padSlots (by decide:5≤9)]
    exact V.add_mem hH (V.smul_mem s hL')
  let p:=F 16-slotConvolution tau kap J0 D0 16
  let J1:=J0+p•padSlots (m:=13) H
  have hJ1:decodeSlots Z U J1∈V:=by
    unfold J1; rw [decodeSlots_add,decodeSlots_smul,decode_padSlots (by decide:9≤13)]
    exact V.add_mem hJ0 (V.smul_mem p hH)
  let D1:=Function.update D0 (2:Fin 9) (D0 2+F 14-slotConvolution tau kap J1 D0 14)
  have hD1:decodeSlots Z U D1∈V:=six_free_update_mem Z U _ _ D0 2 _ (by norm_num [freeSlot]) hD0
  let D2:=Function.update D1 (1:Fin 9) (D1 1+F 13-slotConvolution tau kap J1 D1 13)
  have hD2:decodeSlots Z U D2∈V:=six_free_update_mem Z U _ _ D1 1 _ (by norm_num [freeSlot]) hD1
  let w:=F 12-slotConvolution tau kap J1 D2 12
  let J2:=Function.update J1 (2:Fin 13) (J1 2+F 10-slotConvolution tau kap J1 D2 10-w*T 10)
  have hJ2:decodeSlots Z U J2∈V:=six_free_update_mem Z U _ _ J1 2 _ (by norm_num [freeSlot]) hJ1
  let J3:=Function.update J2 (1:Fin 13) (J2 1+F 9-slotConvolution tau kap J2 D2 9-w*T 9)
  have hJ3:decodeSlots Z U J3∈V:=six_free_update_mem Z U _ _ J2 1 _ (by norm_num [freeSlot]) hJ2
  exact ⟨hJ3,hD2⟩

#print axioms sixJD_mem_original
#print axioms sixJD_members
end
end ChapterSixVolume
