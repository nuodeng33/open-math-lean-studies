import FreeNormalized
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def swapRows (m : ℕ) (mask : ℕ → Bool) (c : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℝ :=
  if k<2*m ∧ mask (k/2)=true then
    if k%2=0 then c (k+1) else c (k-1)
  else c k

lemma swapRows_even {m j : ℕ} (hj : j<m) (mask : ℕ → Bool) (c : ℕ → ℕ → ℝ) :
    swapRows m mask c (2*j) = if mask j then c (2*j+1) else c (2*j) := by
  simp [swapRows,show 2*j<2*m by omega]
lemma swapRows_odd {m j : ℕ} (hj : j<m) (mask : ℕ → Bool) (c : ℕ → ℕ → ℝ) :
    swapRows m mask c (2*j+1) = if mask j then c (2*j) else c (2*j+1) := by
  simp [swapRows,show 2*j+1<2*m by omega,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]

theorem wire_swapRows (m : ℕ) (mask : ℕ → Bool) (c : ℕ → ℕ → ℝ) {j : ℕ} (hj : j≤m) :
    wire X (weights (swapRows m mask c)) j = wire X (weights c) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he := ih (by omega)
    funext i
    simp only [wire,he]
    split
    · unfold weights
      rw [swapRows_even (by omega) mask c,swapRows_odd (by omega) mask c]
      cases mask j <;> simp [mul_comm]
    · rfl

theorem readout_swapRows (m : ℕ) (mask : ℕ → Bool) (c : ℕ → ℕ → ℝ) :
    readout X (weights (swapRows m mask c)) m = readout X (weights c) m := by
  unfold readout
  rw [wire_swapRows m mask c le_rfl]
  simp [weights,swapRows]

def swapRaw (m : ℕ) (mask : ℕ → Bool) (z : RawWeights m) : RawWeights m :=
  encode m (swapRows m mask (slots m z))

theorem rawMap_swap (m : ℕ) (mask : ℕ → Bool) (z : RawWeights m) :
    rawMap m (swapRaw m mask z) = rawMap m z := by
  funext i
  unfold rawMap rawPoly swapRaw
  rw [weights_slots_encode,readout_encode,readout_swapRows]

def swapNormalized (m : ℕ) (mask : ℕ → Bool) (z : NormalizedSource m) : NormalizedSource m :=
  ⟨swapRaw m mask z.val,(normalizedSource_iff m _).mpr (by
    refine ⟨?_,?_⟩
    · intro j hj b hb
      unfold swapRaw
      rw [slots_encode m _ (by omega : 2*j+b < 2*m+1) (by omega : j+1 < m+2)]
      have h : b=0 ∨ b=1 := by omega
      rcases h with rfl|rfl
      · rw [add_zero,swapRows_even hj]
        split
        · exact normalized_pivots z hj (b:=1) (by decide)
        · exact normalized_pivots z hj (b:=0) (by decide)
      · rw [swapRows_odd hj]
        split
        · exact normalized_pivots z hj (b:=0) (by decide)
        · exact normalized_pivots z hj (b:=1) (by decide)
    · unfold swapRaw
      rw [slots_encode m _ (by omega : 2*m<2*m+1) (by omega : m+1<m+2)]
      simp only [swapRows,lt_irrefl,false_and,ite_false]
      exact ((normalizedSource_iff m z.val).mp z.property).2)⟩

/-- For zero-based gate j, the coefficient of the previous lower monic
register in half the difference of the normalized operands. j≥3 is e_(j+1).
This is the raw normalization coordinate, before the centered flag basis. -/
def eRaw (m : ℕ) (z : RawWeights m) (j : ℕ) : ℝ :=
  (slots m z (2*j) j - slots m z (2*j+1) j)/2

theorem eRaw_swap {m j : ℕ} (hj : j<m) (mask : ℕ → Bool) (z : NormalizedSource m) :
    eRaw m (swapNormalized m mask z).val j =
      if mask j then -eRaw m z.val j else eRaw m z.val j := by
  unfold eRaw swapNormalized swapRaw
  rw [slots_encode m _ (by omega : 2*j<2*m+1) (by omega : j<m+2),
      slots_encode m _ (by omega : 2*j+1<2*m+1) (by omega : j<m+2),
      swapRows_even hj,swapRows_odd hj]
  cases mask j
  · simp
  · simp; ring

/-- Perturb only the lower register coordinate of the first operand. All gate
pivots and output row coordinates, including leading readout, are unchanged. -/
def shiftRows (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (k i : ℕ) : ℝ :=
  if k<2*m ∧ k%2=0 ∧ i=k/2 then c k i + 2*s (k/2) else c k i

def shiftRaw (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m) : RawWeights m :=
  encode m (shiftRows m s (slots m z))

def shiftNormalized (m : ℕ) (s : ℕ → ℝ) (z : NormalizedSource m) : NormalizedSource m :=
  ⟨shiftRaw m s z.val,(normalizedSource_iff m _).mpr (by
    refine ⟨?_,?_⟩
    · intro j hj b hb
      unfold shiftRaw
      rw [slots_encode m _ (by omega : 2*j+b<2*m+1) (by omega : j+1<m+2)]
      have h : ¬(2*j+b<2*m ∧ (2*j+b)%2=0 ∧ j+1=(2*j+b)/2) := by omega
      simp only [shiftRows,h,ite_false]
      exact normalized_pivots z hj hb
    · unfold shiftRaw
      rw [slots_encode m _ (by omega : 2*m<2*m+1) (by omega : m+1<m+2)]
      simp only [shiftRows,lt_irrefl,false_and,ite_false]
      exact ((normalizedSource_iff m z.val).mp z.property).2)⟩

theorem eRaw_shift {m j : ℕ} (hj : j<m) (s : ℕ → ℝ) (z : NormalizedSource m) :
    eRaw m (shiftNormalized m s z).val j = eRaw m z.val j + s j := by
  unfold eRaw shiftNormalized shiftRaw
  rw [slots_encode m _ (by omega : 2*j<2*m+1) (by omega : j<m+2),
      slots_encode m _ (by omega : 2*j+1<2*m+1) (by omega : j<m+2)]
  simp [shiftRows,show 2*j<2*m by omega,show (2*j+1)%2=1 by omega]
  ring

theorem shiftNormalized_top (m : ℕ) (s : ℕ → ℝ) (z : NormalizedSource m) :
    rawMap m (shiftNormalized m s z).val (Fin.last (2^m)) =
      rawMap m z.val (Fin.last (2^m)) := by
  rw [normalized_readout_top,normalized_readout_top]
  unfold shiftNormalized shiftRaw
  rw [slots_encode m _ (by omega : 2*m<2*m+1) (by omega : m+1<m+2)]
  simp [shiftRows]

theorem continuous_shift (m : ℕ) (s : ℕ → ℝ) (z : NormalizedSource m) :
    Continuous (fun t : ℝ => shiftNormalized m (fun j => t*s j) z) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  change Continuous (fun t : ℝ => shiftRows m (fun j => t*s j) (slots m z.val) (k.val/(m+2)) (k.val%(m+2)))
  unfold shiftRows
  split
  · fun_prop
  · exact continuous_const

theorem shift_zero (m : ℕ) (z : NormalizedSource m) : shiftNormalized m (fun _ => 0) z = z := by
  apply Subtype.ext
  change encode m (shiftRows m (fun _ => 0) (slots m z.val)) = z.val
  have h : shiftRows m (fun _ => 0) (slots m z.val) = slots m z.val := by
    funext k i
    unfold shiftRows
    split <;> simp
  rw [h,encode_slots_exact]
end
end MF01.General
