import GateVector
import HigherTransport
namespace MF01.General
open Polynomial Set SignBudget
noncomputable section
set_option maxHeartbeats 1200000
theorem higherRawBad_iff_pair {m k:ℕ} (hk:2 ≤ k) (hkm:k+3 ≤ m)
    (x:ChartAmbient m) (hx:x∈chartDomain m) :
    x∈higherRawBad m (k+3) (by omega) hkm ↔
     let p:=ambientExtractData m x.1
     pairDependent (phi (canonicalFlag p.u p.d) k (gateD p.u p.d (k-1)))
       (phi (canonicalFlag p.u p.d) k (gateK p.u p.d k)) := by
  let i:=k+3
  have hi:5 ≤ i:=by omega
  have him:i ≤ m:=hkm
  let y:=centeredAmbientExtract m x
  let p:=ambientExtractData m x.1
  let q:=packedData m y.1
  let r:=(splitSlots (higherSlots m i hi him) y).1
  let b:=higherBase m i hi him r
  have hag:CenteredAgree m q p:=packedData_pack_agree (by omega) p
  have hU (j l:ℕ) (hj:3 ≤ j) (hjm:j ≤ m) (hl:l<j-1):b.u j l=p.u j l := by
    unfold b r
    rw [higherBase_u m i hi him y hj hjm hl,hag.hu j hj hjm l hl]
  have hD (j l:ℕ) (hj:3 ≤ j) (hjm:j ≤ m) (hl:l<j-1)
      (hoff:(j≠i-1∧j≠i)∨(l≠i-3∧l≠1∧l≠0)):b.d j l=p.d j l:=by
    unfold b r
    rw [higherBase_d m i hi him y hj hjm hl hoff,hag.hd j hj hjm l hl]
  have hN (j:ℕ) (hj:j ≤ k+1):canonicalFlag b.u b.d j=canonicalFlag p.u p.d j := by
    apply canonicalFlag_active_congr _ _ _ _ (k+1) ?_ ?_ j hj
    · intro l a hl ha
      exact hU _ _ (by omega) (by omega) (by omega)
    · intro l a hl ha
      exact hD _ _ (by omega) (by omega) (by omega) (Or.inl ⟨by omega,by omega⟩)
  have hE:b.d i (i-2)=p.d i (i-2):=hD i (i-2) (by omega) him (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
  have hC1 : lowerPart b.u b.d k (b.d (i-1))=lowerPart p.u p.d k (p.d (k+2)):=by
    apply lowerPart_congr _ _ _ _ _ _ _ hN
    intro j hj hjk
    have he:i-1=k+2:=by omega
    rw [←he]
    exact hD _ _ (by omega) (by omega) (by omega) (Or.inr ⟨by omega,by omega,by omega⟩)
  have hC2 : lowerPart b.u b.d k (fun j=>b.d i j-b.d i (i-2)*b.u (i-1) j)=
      lowerPart p.u p.d k (fun j=>p.d (k+3) j-gateE p.d k*p.u (k+2) j) := by
    apply lowerPart_congr _ _ _ _ _ _ _ hN
    intro j hj hjk
    have h1:i-1=k+2:=by omega
    have h2:i-2=k+1:=by omega
    rw [hD i j (by omega) him (by omega) (Or.inr ⟨by omega,by omega,by omega⟩),hE,hU _ _ (by omega) (by omega) (by omega)]
    rw [h1,h2]
    rfl
  have hV1 : vector (canonicalFlag b.u b.d k) (lowerPart b.u b.d k (b.d (i-1)))
      ((higherUFeature p i) 0) ((higherUFeature p i) 1) ((higherUFeature p i) 2) =
      gateD p.u p.d (k-1) := by
    rw [hN k (by omega),hC1,gateD_vector p.u p.d k hk]
    simp [higherUFeature,show i-1=k+2 by omega,show i-3=k by omega]
  have hV2 : vector (canonicalFlag b.u b.d k) (lowerPart b.u b.d k (fun j=>b.d i j-b.d i (i-2)*b.u (i-1) j))
      ((higherVFeature p i) 0) ((higherVFeature p i) 1) ((higherVFeature p i) 2) =
      gateK p.u p.d k := by
    rw [hN k (by omega),hC2,gateK_vector p.u p.d k hk]
    simp [higherVFeature,gateE,show i-1=k+2 by omega,show i-2=k+1 by omega,show i-3=k by omega,i]
  change (x∈chartDomain m ∧ higherSplitData m i hi him x∈higherDependence m i hi him) ↔ _
  rw [and_iff_right hx]
  unfold higherDependence recursiveDependence trueDependence
  change pairDependent (phi (canonicalFlag b.u b.d) (i-3)
      (vector (canonicalFlag b.u b.d (i-3)) (lowerPart b.u b.d (i-3) (b.d (i-1)))
       ((higherUFeature p i) 0) ((higherUFeature p i) 1) ((higherUFeature p i) 2)))
      (phi (canonicalFlag b.u b.d) (i-3)
      (vector (canonicalFlag b.u b.d (i-3)) (lowerPart b.u b.d (i-3) (fun j=>b.d i j-b.d i (i-2)*b.u (i-1) j))
       ((higherVFeature p i) 0) ((higherVFeature p i) 1) ((higherVFeature p i) 2))) ↔ _
  rw [show i-3=k by omega,hV1,hV2,phi_flags_congr _ _ _ _ _ _ hN,phi_flags_congr _ _ _ _ _ _ hN]

theorem fourthRawBad_iff_pair {m:ℕ} (hm:4 ≤ m) (x:ChartAmbient m) (hx:x∈chartDomain m) :
    x∈fourthRawBad m hm ↔
      let p:=ambientExtractData m x.1
      lowS p.d*lowT p.d=0 ∧ fourthF p.u p.d*fourthG p.u p.d=0 := by
  unfold fourthRawBad
  simp only [mem_ofPred_eq,and_iff_right hx]
  unfold fourthFeature lowS lowT fourthF fourthG fourthE lowA lowB
  norm_num
  ring_nf
  tauto
#print axioms higherRawBad_iff_pair
#print axioms fourthRawBad_iff_pair
end
end MF01.General

