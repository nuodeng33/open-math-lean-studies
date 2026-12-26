import SixQuotientRecurrence
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

def padSlots {n m:ℕ} (a:Fin n→ℝ) : Fin m→ℝ :=
  fun k=>if h:k.val<n then a ⟨k.val,h⟩ else 0

theorem decode_padSlots {n m:ℕ} (hn:n≤m) (Z U:P) (a:Fin n→ℝ):
    decodeSlots Z U (padSlots (m:=m) a)=decodeSlots Z U a := by
  let f:ℕ→P:=fun j=>if h:j<n then a ⟨j,h⟩•slotBasis Z U j else 0
  calc
    _ = ∑ k ∈ Finset.range m,f k := by
      unfold decodeSlots
      rw [←Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk:k.val<n <;> simp [f,padSlots,hk]
    _ = ∑ k ∈ Finset.range n,f k := by
      symm
      apply Finset.sum_subset (Finset.range_mono hn)
      intro k _ hk
      have hkn:¬k<n:=by simpa using hk
      simp [f,hkn]
    _ = _ := by
      rw [←Fin.sum_univ_eq_sum_range]
      unfold decodeSlots
      apply Finset.sum_congr rfl
      intro k _
      simp [f,k.isLt]

theorem slotConvolution_above {n m:ℕ} (tau kap:ℝ) (a:Fin n→ℝ) (b:Fin m→ℝ)
    (k:Fin (n+m)) (hk:n+m-1≤k.val) :
    slotConvolution tau kap a b k=0 := by
  unfold slotConvolution
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  exact slotPairCoeff_zeroAbove _ _ _ _ _ _ _ (by omega)

def sixW (tau kap:ℝ) (Y:Fin 33→ℝ) (F:Fin 21→ℝ) (G:Fin 13→ℝ) : Fin 34→ℝ :=
  padSlots Y-slotConvolution tau kap F G

def sixW_A (W:Fin 34→ℝ):ℝ:=W ⟨12,by decide⟩
def sixW_C (W:Fin 34→ℝ) (T:Fin 13→ℝ):ℝ:=W ⟨8,by decide⟩-sixW_A W*T ⟨8,by decide⟩
def sixWActive (k:ℕ):Prop:=k=11∨k=10∨k=9∨k=7∨k=6∨k=5∨k=3

/-- Original seven W residual equations close the entire physical
last output, since the actual quotient handles every high coefficient
and the two monic pivots discharge W12 and W8. Free 0,1,2,4 remain
untested and legally readable. -/
theorem sixW_mem_original (Z U:P) (tau kap:ℝ) (Y:Fin 33→ℝ) (G:Fin 13→ℝ)
    (T:Fin 13→ℝ) (H:Fin 9→ℝ) (hu:U^2=tau•Z+kap•(1:P))
    (hg:G ⟨12,by decide⟩=1) (ht:T ⟨12,by decide⟩=1) (hh:H ⟨8,by decide⟩=1)
    (heq:∀ k:Fin 34,sixWActive k.val→
      sixW tau kap Y (sixQuot tau kap Y G) G k=
        sixW_A (sixW tau kap Y (sixQuot tau kap Y G) G)*padSlots T k+
        sixW_C (sixW tau kap Y (sixQuot tau kap Y G) G) T*padSlots H k) :
    decodeSlots Z U Y-decodeSlots Z U (sixQuot tau kap Y G)*decodeSlots Z U G
      ∈extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T) := by
  let F:=sixQuot tau kap Y G
  let W:=sixW tau kap Y F G
  let a:=sixW_A W
  let c:=sixW_C W T
  have hW:decodeSlots Z U W=decodeSlots Z U Y-decodeSlots Z U F*decodeSlots Z U G:=by
    unfold W sixW
    rw [decodeSlots_sub,decode_padSlots (by decide:33≤34),decode_convolution Z U tau kap F G hu]
  have hc : ∀ k:Fin 34,¬freeSlot k.val→W k=a*padSlots T k+c*padSlots H k:=by
    intro k hk
    by_cases hhigh:12<k.val
    · have hzero:W k=0:=by
        by_cases h33:k.val<33
        · unfold W sixW
          simp only [Pi.sub_apply,padSlots,dite_eq_left h33]
          rw [sixQuot_high tau kap Y G hg ⟨k.val,h33⟩ hhigh]
          exact sub_self _
        · have htop:33≤k.val:=by omega
          unfold W sixW
          simp only [Pi.sub_apply,padSlots,dite_eq_right h33]
          rw [slotConvolution_above tau kap F G k (by omega)]
          exact sub_self _
      rw [hzero]
      simp [padSlots,show ¬k.val<13 by omega,show ¬k.val<9 by omega]
    · by_cases h12:k.val=12
      · have he:k=⟨12,by decide⟩:=Fin.ext h12
        subst k
        simp [a,sixW_A,padSlots]
        have ht' : T (12:Fin 13)=1 := ht
        rw [ht',mul_one]
      · by_cases h8:k.val=8
        · have he:k=⟨8,by decide⟩:=Fin.ext h8
          subst k
          simp [a,c,sixW_A,sixW_C,padSlots]
          have hh' : H (8:Fin 9)=1 := hh
          rw [hh']; ring
        · exact heq k (by unfold sixWActive; unfold freeSlot at hk; omega)
  have hmem := residualSpan_of_slots Z U (decodeSlots Z U H) (decodeSlots Z U T)
    W (padSlots (m:=34) H) (padSlots (m:=34) T) a c
    (decode_padSlots (by decide) Z U H) (decode_padSlots (by decide) Z U T) hc
  rw [hW] at hmem
  exact hmem

#print axioms sixW_mem_original
end
end ChapterSixVolume
