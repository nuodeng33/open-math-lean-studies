import GateDegree
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
open scoped BigOperators
namespace MF01.General
noncomputable section

/-- Product register scale induced by the two operand row scales. -/
def registerScale (s : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i < 2 then 1 else s (2*(i-2)) * s (2*(i-2)+1)

def rowScale (m : ℕ) (s : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j < 2*m then s j else 1

/-- Original padded coordinate graph: inactive padding entries are unchanged. -/
def gaugeRows (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if i < j/2+2 then rowScale m s j * c j i / registerScale s i else c j i

lemma registerScale_nonzero (s : ℕ → ℝ) (hs : ∀ j, s j ≠ 0) (i : ℕ) : registerScale s i ≠ 0 := by
  unfold registerScale
  split
  · norm_num
  · exact mul_ne_zero (hs _) (hs _)

lemma line_gauge {l k : ℕ} (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (w v : ℕ → Poly) (hk : l = k/2)
    (hs : ∀ j, s j ≠ 0)
    (hw : ∀ i < l+2, w i = C (registerScale s i) * v i) :
    line l w (row (gaugeRows m s c k)) = C (rowScale m s k) * line l v (row (c k)) := by
  unfold line
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hw i hi']
  simp only [row,gaugeRows,ite_eq_left (hk ▸ hi')]
  have hn := registerScale_nonzero s hs i
  rw [←mul_assoc,←C_mul,show rowScale m s k*c k i/registerScale s i*registerScale s i =
      rowScale m s k*c k i from div_mul_cancel₀ _ hn,C_mul]
  ring

theorem wire_gauge (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hs : ∀ j, s j ≠ 0) (l : ℕ) (hl : l ≤ m) :
    ∀ i < l+2, wire X (weights (gaugeRows m s c)) l i =
      C (registerScale s i) * wire X (weights c) l i := by
  induction l with
  | zero =>
    intro i hi
    have h : i<2 := by omega
    simp [wire,registerScale,h]
  | succ l ih =>
    intro i hi
    simp only [wire]
    split
    · rename_i h
      have hl' : l ≤ m := by omega
      have h1 := line_gauge m s c (wire X (weights (gaugeRows m s c)) l)
        (wire X (weights c) l) (l:=l) (k:=2*l) (by omega) hs (ih hl')
      have h2 := line_gauge m s c (wire X (weights (gaugeRows m s c)) l)
        (wire X (weights c) l) (l:=l) (k:=2*l+1) (by omega) hs (ih hl')
      change line l (wire X (weights (gaugeRows m s c)) l) (weights (gaugeRows m s c) (2*l)) = _ at h1
      change line l (wire X (weights (gaugeRows m s c)) l) (weights (gaugeRows m s c) (2*l+1)) = _ at h2
      rw [h1,h2]
      subst i
      simp only [registerScale,show ¬l+2<2 by omega,ite_false,show l+2-2=l by omega,rowScale,
        ite_eq_left (show 2*l < 2*m by omega),ite_eq_left (show 2*l+1 < 2*m by omega),C_mul]
      simp only [weights]; ring
    · exact ih (by omega) i (by omega)

/-- Actual readout invariant under arbitrary independent nonzero row scales. -/
theorem readout_gauge (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hs : ∀ j, s j ≠ 0) :
    readout X (weights (gaugeRows m s c)) m = readout X (weights c) m := by
  unfold readout
  have h := line_gauge m s c (wire X (weights (gaugeRows m s c)) m)
    (wire X (weights c) m) (l:=m) (k:=2*m) (by omega) hs (wire_gauge m s c hs m le_rfl)
  change line m (wire X (weights (gaugeRows m s c)) m) (weights (gaugeRows m s c) (2*m)) = _ at h
  simpa [rowScale,weights] using h

theorem operandTop_gauge (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hs : ∀ j, s j ≠ 0) {j b : ℕ} (hj : j < m) (hb : b < 2) :
    operandTop (gaugeRows m s c) j b = s (2*j+b) * operandTop c j b := by
  unfold operandTop
  have hw := wire_gauge m s c hs j hj.le (j+1) (by omega)
  simp only [topWire,hw,coeff_C_mul,gaugeRows,ite_eq_left (show j+1 < (2*j+b)/2+2 by omega),
    rowScale,ite_eq_left (show 2*j+b < 2*m by omega)]
  have hn := registerScale_nonzero s hs (j+1)
  field_simp [hn]

theorem gaugeRows_inverse (m : ℕ) (s : ℕ → ℝ) (c : ℕ → ℕ → ℝ) (hs : ∀ j, s j ≠ 0) :
    gaugeRows m (fun j => (s j)⁻¹) (gaugeRows m s c) = c := by
  funext j i
  by_cases hi : i<j/2+2
  · simp only [gaugeRows,hi,ite_true]
    unfold rowScale registerScale
    split <;> split <;> simp [hs] <;> field_simp [hs]
  · simp [gaugeRows,hi]

/-- Independent signed operand scale choices can be realized in the original
finite padded source while preserving the polynomial exactly. -/
theorem raw_rescale_operands {m : ℕ} {z : RawWeights m} (hz : z ∈ fullDegree m)
    (a : ℕ → ℝ) (ha : ∀ j, a j ≠ 0) :
    ∃ z' : RawWeights m, rawMap m z' = rawMap m z ∧
      ∀ j < m, ∀ b < 2, operandTop (slots m z') j b = a (2*j+b) := by
  let c := slots m z
  have hc := (fullDegree_forces_gates hz).2.2
  let s : ℕ → ℝ := fun k => if k<2*m then a k / operandTop c (k/2) (k%2) else 1
  have hs : ∀ k, s k ≠ 0 := by
    intro k
    unfold s
    split
    · rename_i hk
      apply div_ne_zero (ha k)
      have hh := hc (k/2) (by omega)
      have hb : k%2=0 ∨ k%2=1 := by omega
      rcases hb with hb|hb
      · simpa [hb] using hh.1
      · simpa [hb] using hh.2
    · norm_num
  let c' := gaugeRows m s c
  refine ⟨encode m c',?_,?_⟩
  · funext i
    unfold rawMap rawPoly
    rw [weights_slots_encode,readout_encode,readout_gauge m s c hs]
  · intro j hj b hb
    have hrow : operandTop (slots m (encode m c')) j b = operandTop c' j b := by
      unfold operandTop
      rw [slots_encode m c' (by omega : 2*j+b < 2*m+1) (by omega : j+1 < m+2)]
      have hwire : wire X (weights (slots m (encode m c'))) j = wire X (weights c') j :=
        wire_congr X (by
          intro k i hk hi
          unfold weights row
          rw [slots_encode m c' (by omega : k<2*m+1) (by omega : i<m+2)])
      unfold topWire
      rw [hwire]
    rw [hrow,operandTop_gauge m s c hs hj hb]
    unfold s
    rw [ite_eq_left (by omega : 2*j+b<2*m),show (2*j+b)/2=j by omega,show (2*j+b)%2=b by omega]
    have hn : operandTop c j b ≠ 0 := by
      have hh := hc j hj
      have h : b=0 ∨ b=1 := by omega
      rcases h with rfl|rfl
      · exact hh.1
      · exact hh.2
    exact div_mul_cancel₀ _ hn

end
end MF01.General
