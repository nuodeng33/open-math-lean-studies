import KSFullGramQuat

namespace KSGram
open KSClifford Finset KSEnergy
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

abbrev Family (N : Type*) := (Fin 4 × N × N) ⊕ (Fin 4 × Fin 6)

def atomPart (A B D : Mat ℝ N) (k : Fin 4) (i j : N) :=
  if k=0 then (16:ℝ) • basic A B (atom i j) else (4:ℝ) • plus D (basic A B) (atom i j)

def size : Fin 4 → ℤ := ![64,32,16,16]

def factors (A B D : Mat ℝ N) (P : Fin 6 → Mat ℝ N) : Family N → Mat ℝ N
  | .inl (k,i,j) => atomPart A B D k i j
  | .inr (k,r) => (size k:ℝ) • P r

omit [DecidableEq N] [Fintype N] in
theorem scaleSq (X : Mat ℝ N) (r : ℝ) (a b c d : N) :
    sq4 (r • X) a b c d = r^2 * sq4 X a b c d := by
  simp only [sq4,Matrix.smul_apply,smul_eq_mul]
  ring

theorem factorsSum (A B D : Mat ℝ N) (P : Fin 6 → Mat ℝ N) (a b c d : N) :
    uSquare (factors A B D P) a b c d =
      256 * (∑ i, ∑ j, sq4 (basic A B (atom i j)) a b c d) +
      48 * (∑ i, ∑ j, sq4 (plus D (basic A B) (atom i j)) a b c d) +
      5632 * (∑ k, sq4 (P k) a b c d) := by
  simp only [uSquare,Fintype.sum_sum_type,Fintype.sum_prod_type,Fin.sum_univ_four]
  simp [factors,size,atomPart,scaleSq,←mul_sum]
  ring

theorem actualMass {A B D : Mat ℝ N} (h : Quaternion A B D)
    (P : Fin 6 → Mat ℝ N) (a b c d : N) :
    uSquare (factors A B D P) a b c d =
      -5632 * (sq4 A a b c d + sq4 B a b c d + sq4 (B*A) a b c d -
        ∑ k, sq4 (P k) a b c d) - 1536 * sq4 D a b c d := by
  rw [factorsSum,h.firstMass,h.secondMass]
  ring

omit [DecidableEq N] in
theorem scaled {A X : Mat ℝ N} (r : ℝ) (k : Xᵀ = -X) (h : primitive A (-A) X) :
    (r • X)ᵀ = -(r • X) ∧ primitive A (-A) (r • X) := by
  obtain ⟨a,b⟩ := h
  refine ⟨by rw [Matrix.transpose_smul,k,smul_neg],?_,?_⟩
  · rw [turn,mul_smul_comm,smul_mul_assoc,show A*X*Aᵀ=X from a]
  rw [mul_smul_comm,Matrix.trace_smul,b,smul_zero]

theorem goodFactors {A B D : Mat ℝ N} (h : Quaternion A B D)
    (P : Fin 6 → Mat ℝ N) (hp : ∀ k, (P k)ᵀ = -P k ∧
        conjugate A (P k) = P k ∧ conjugate B (P k) = P k)
    (i : Family N) :
    (factors A B D P i)ᵀ = -factors A B D P i ∧ primitive A (-A) (factors A B D P i) := by
  rcases i with ⟨t,a,b⟩|⟨t,j⟩
  · rw [factors,atomPart]
    split
    · exact scaled _ (h.firstAverage.skew _ (skewAtom _ _)) (h.primitiveOf (h.firstFixed _))
    exact scaled _ (h.secondAverage.skew _ (skewAtom _ _)) (h.primitiveOf (h.secondFixed _))
  exact scaled _ (hp j).1 (h.primitiveOf (hp j).2)

end
end KSGram
