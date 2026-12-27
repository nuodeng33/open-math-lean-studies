import SecondFiniteBiJetBatch
import SixthRatDirectDiv
open Polynomial
namespace MultiplicationBudget.BRowBridge
open MF25.ReflectionSixthPacket.RatJet
open OrderedB
noncomputable section
variable {A:Type} [CommRing A] [Algebra ℚ A]
set_option maxHeartbeats 1800000

/-- Direct coefficient convolution of the literal quotient and divisor.
    Both independently square-zero marker directions are truncated, never the mixed term. -/
def biEvalSlotTable (x:ℕ→A) (p:List RP):List A:=p.map (evalR 45 x)

def biRatConv (q h:List RP) (i:ℕ) : ℕ→RP
  | 0=>[]
  | j+1=>mergeRat (biRatConv q h i j) (mulBiRatTrim 43 44 (q.getD j []) (h.getD (i-j) []))

def biRatSlotsBound : List RP→Bool
  | []=>true
  | p::ps=>expsLeR 45 10 p && biRatSlotsBound ps

lemma biRatSlotsBound_getD : ∀ (p:List RP) (i:ℕ),biRatSlotsBound p=true→expsLeR 45 10 (p.getD i [])=true
  | [],i,_=>by simp [expsLeR]
  | a::p,0,h=>by
    simp only [biRatSlotsBound,Bool.and_eq_true] at h
    exact h.1
  | a::p,i+1,h=>by
    simp only [biRatSlotsBound,Bool.and_eq_true] at h
    exact biRatSlotsBound_getD p i h.2

lemma biRatSlot_getD (x:ℕ→A) (p:List RP) (i:ℕ) :
    (biEvalSlotTable x p).getD i 0=evalR 45 x (p.getD i []) := by
  exact List.getD_map (l:=p) (d:=[]) (evalR 45 x)

theorem biRatConv_sound (x:ℕ→A) (h43:(x 43)^2=0) (h44:(x 44)^2=0) (q h:List RP)
    (hq:biRatSlotsBound q=true) (hh:biRatSlotsBound h=true) (i:ℕ) : ∀ k,
      evalR 45 x (biRatConv q h i k)=∑ j∈Finset.range k,evalR 45 x (q.getD j [])*evalR 45 x (h.getD (i-j) [])
  | 0=>by simp [biRatConv,evalR]
  | k+1=>by
    rw [biRatConv,evalR_merge,evalR_mulBiTrim 45 43 44 (by decide) (by decide) x h43 h44 (d1:=10) (d2:=10) (by decide)
      _ _ (biRatSlotsBound_getD q k hq) (biRatSlotsBound_getD h (i-k) hh),
      biRatConv_sound x h43 h44 q h hq hh i k,Finset.sum_range_succ]

variable [Nontrivial A]
/-- A direct symbolic coefficient check of P=R+QH suffices by the genuine
    original monic-division uniqueness theorem. No intermediate division
    arithmetic or chosen branch is assumed. -/
theorem bi_direct_division_of_literal (x:ℕ→A) (h43:(x 43)^2=0) (h44:(x 44)^2=0)
    (p q h r:List RP) (m N:ℕ) (hm:0<m)
    (hP:p.length ≤ N) (hQR:q.length+h.length ≤ N) (hr:r.length ≤ m) (hN:m ≤ N)
    (hq:Centered (slotPoly (biEvalSlotTable x q)) m)
    (hqb:biRatSlotsBound q=true) (hhb:biRatSlotsBound h=true)
    (hcert:∀ i<N,mergeRat (biRatConv q h i (i+1)) (r.getD i [])=p.getD i []) :
      (slotPoly (biEvalSlotTable x p)/ₘslotPoly (biEvalSlotTable x q),slotPoly (biEvalSlotTable x p)%ₘslotPoly (biEvalSlotTable x q))=
      (slotPoly (biEvalSlotTable x h),slotPoly (biEvalSlotTable x r)) := by
  have hid:slotPoly (biEvalSlotTable x r)+slotPoly (biEvalSlotTable x q)*slotPoly (biEvalSlotTable x h)=slotPoly (biEvalSlotTable x p) := by
    ext i
    rw [coeff_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [slotPoly_coeff,biRatSlot_getD]
    by_cases hi:i<N
    · have H:=congrArg (evalR 45 x) (hcert i hi)
      rw [evalR_merge,biRatConv_sound x h43 h44 q h hqb hhb i] at H
      rw [add_comm,H]
    · have hsum : (∑ j∈Finset.range (i+1),evalR 45 x (q.getD j [])*evalR 45 x (h.getD (i-j) []))=0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hji : j ≤ i :=Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        by_cases hjq:q.length ≤ j
        · rw [List.getD_eq_default _ _ hjq];simp [evalR]
        · have hjh:h.length ≤ i-j:=by omega
          rw [List.getD_eq_default _ _ hjh];simp [evalR]
      rw [List.getD_eq_default _ _ (show r.length ≤ i by omega),List.getD_eq_default _ _ (show p.length ≤ i by omega),hsum]; simp [evalR]
  have hrc:(biEvalSlotTable x r).length ≤ (m-1)+1:=by
    unfold biEvalSlotTable;rw [List.length_map];omega
  have hdeg:(slotPoly (biEvalSlotTable x r)).natDegree ≤ m-1:=slotPoly_natDegree_bound _ _ hrc
  have hgdeg:(slotPoly (biEvalSlotTable x r)).degree<(slotPoly (biEvalSlotTable x q)).degree := by
    rw [degree_eq_natDegree hq.monic.ne_zero,hq.degree]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show (slotPoly (biEvalSlotTable x r)).natDegree < m by omega))
  obtain ⟨hQ,hR⟩:=div_modByMonic_unique (slotPoly (biEvalSlotTable x h)) (slotPoly (biEvalSlotTable x r)) hq.monic ⟨hid,hgdeg⟩
  rw [hQ,hR]

/-- Kernel-check all actual division coefficients in one bounded Boolean table. -/
def biDivCheck (p q h r:List RP) (N:ℕ):Bool:=
  (List.range N).all (fun i=>decide (mergeRat (biRatConv q h i (i+1)) (r.getD i [])=p.getD i []))

theorem biDivCheck_sound (p q h r:List RP) (N:ℕ) (hb:biDivCheck p q h r N=true):
    ∀ i<N,mergeRat (biRatConv q h i (i+1)) (r.getD i [])=p.getD i []:=by
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp hb i (List.mem_range.mpr hi))

/-- True monic and centered shape from exact top and preceding coefficients
in the literal quotient divisor table. -/
theorem biLiteral_centered (x:ℕ→A) (q:List RP) (m:ℕ) (hm:0<m)
    (hl:q.length≤m+1) (ht:q.getD m []=[(0,1)]) (hc:q.getD (m-1) []=[]):
    Centered (slotPoly (biEvalSlotTable x q)) m:=by
  apply slotPoly_centered _ m hm (by simpa [biEvalSlotTable] using hl)
  · rw [biRatSlot_getD,ht];simp [evalR,MultiplicationBudget.BReflection.TransferBase64.evalMKey_zero]
  · rw [biRatSlot_getD,hc];rfl

#print axioms biRatConv_sound
#print axioms bi_direct_division_of_literal
#print axioms biDivCheck_sound
#print axioms biLiteral_centered
end
end MultiplicationBudget.BRowBridge
