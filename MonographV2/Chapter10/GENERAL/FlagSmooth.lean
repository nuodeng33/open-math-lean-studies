import DependenceCover
namespace MF01.General
open Polynomial
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

def CoeffSmooth (f:P₀→P) : Prop := ∀ n, ContDiff ℝ 1 (fun p => (f p).coeff n)

theorem coeffSmooth_const (c:P) : CoeffSmooth (fun _ : P₀ => c) := fun _ => contDiff_const

theorem coeffSmooth_add {f g:P₀→P} (hf:CoeffSmooth f) (hg:CoeffSmooth g) :
    CoeffSmooth (fun p => f p+g p) := by
  intro n
  simp only [coeff_add]
  exact (hf n).add (hg n)

theorem coeffSmooth_sub {f g:P₀→P} (hf:CoeffSmooth f) (hg:CoeffSmooth g) :
    CoeffSmooth (fun p => f p-g p) := by
  intro n
  simp only [coeff_sub]
  exact (hf n).sub (hg n)

theorem coeffSmooth_mul {f g:P₀→P} (hf:CoeffSmooth f) (hg:CoeffSmooth g) :
    CoeffSmooth (fun p => f p*g p) := by
  intro n
  simp only [coeff_mul]
  apply ContDiff.sum
  intro ij _
  exact (hf ij.1).mul (hg ij.2)

theorem coeffSmooth_pow {f:P₀→P} (hf:CoeffSmooth f) (k:ℕ) :
    CoeffSmooth (fun p => f p^k) := by
  induction k with
  | zero => simpa using coeffSmooth_const (P₀:=P₀) 1
  | succ k hk => simpa only [pow_succ] using coeffSmooth_mul hk hf

theorem coeffSmooth_C {f:P₀→ℝ} (hf:ContDiff ℝ 1 f) : CoeffSmooth (fun p => C (f p)) := by
  intro n
  by_cases hn:n=0
  · subst n
    simpa using hf
  · simp [coeff_C,hn]
    exact contDiff_const

theorem coeffSmooth_sum {ι : Type*} (s:Finset ι) {f:ι→P₀→P}
    (hf:∀ i∈s,CoeffSmooth (f i)) : CoeffSmooth (fun p => ∑ i∈s,f i p) := by
  intro n
  simp only [finsetSum_coeff]
  apply ContDiff.sum
  intro i hi
  exact hf i hi n

theorem reduction_smooth {N:P₀→ℕ→P} {W:P₀→P} (hN:∀j,CoeffSmooth (fun p => N p j))
    (hW:CoeffSmooth W) (k:ℕ) :
    CoeffSmooth (fun p => reduction (N p) k (W p)) := by
  unfold reduction
  apply coeffSmooth_sub (coeffSmooth_sub hW (coeffSmooth_C (hW 0)))
  exact coeffSmooth_sum _ (fun j _ => coeffSmooth_mul (coeffSmooth_C (hW (2^j))) (hN j))

theorem third_smooth {N:P₀→ℕ→P} {W:P₀→P} (hN:∀j,CoeffSmooth (fun p => N p j))
    (hW:CoeffSmooth W) (k:ℕ) :
    ContDiff ℝ 1 (fun p => third (N p) k (W p)) := by
  simp_rw [third_apply]
  exact reduction_smooth hN hW k 3

theorem readTri_smooth {N:P₀→ℕ→P} {W:P₀→P} {g u v:P₀→ℝ}
    (hN:∀j,CoeffSmooth (fun p => N p j)) (hW:CoeffSmooth W) (k:ℕ)
    (hg:ContDiff ℝ 1 g) (hu:ContDiff ℝ 1 u) (hv:ContDiff ℝ 1 v) (i:Fin 3) :
    ContDiff ℝ 1 (fun p => readTri (N p) k (g p) (u p) (v p) (W p) i) := by
  have hred := reduction_smooth hN hW k
  fin_cases i
  · simpa [readTri,reducedCoeff_apply] using hred (2^k+2)
  · simpa [readTri,reducedCoeff_apply] using (hred (2^k+1)).sub (hg.mul (hred (2^k+2)))
  · simpa [readTri,reducedCoeff_apply] using ((hred 3).sub (hu.mul (hred (2^k+2)))).sub (hv.mul ((hred (2^k+1)).sub (hg.mul (hred (2^k+2)))))

/-- No constancy of earlier flags is needed: every coefficient is allowed to
depend smoothly on the shared free parameters. -/
theorem trueFamily_smooth {N:P₀→ℕ→P} {Z:P₀→P}
    (hN:∀j,CoeffSmooth (fun p => N p j)) (hZ:CoeffSmooth Z) (k:ℕ) :
    (trueFamily N Z k).Smooth := by
  have hnk := hN k
  have hsq := coeffSmooth_pow hnk 2
  have hnx2 := coeffSmooth_mul hnk (coeffSmooth_const (P₀:=P₀) (X^2))
  have hnx := coeffSmooth_mul hnk (coeffSmooth_const (P₀:=P₀) X)
  have hA : ContDiff ℝ 1 (fun p => trueA (N p) k) := by
    unfold trueA
    exact (hsq _).sub (hN (k+1) _)
  have hB : ContDiff ℝ 1 (fun p => trueB (N p) k) := by
    unfold trueB
    exact ((hsq _).sub (hN (k+1) _)).sub ((hnk _).mul hA)
  have hu := third_smooth hN hnx2 k
  have hv := third_smooth hN hnx k
  refine ⟨hA,hB,?_,?_,?_⟩
  · unfold trueFamily trueC
    exact ((third_smooth hN hsq k).sub (hu.mul hA)).sub (hv.mul hB)
  · intro i j
    have hz0 := coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) (C 2)) (coeffSmooth_mul hnk hZ)
    have hz1 := coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) (C 2)) (coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) (X^2)) hZ)
    have hz2 := coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) (C 2)) (coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) X) hZ)
    fin_cases j
    · exact readTri_smooth hN hz0 k (hnk _) hu hv i
    · exact readTri_smooth hN hz1 k (hnk _) hu hv i
    · exact readTri_smooth hN hz2 k (hnk _) hu hv i
  · intro i
    exact readTri_smooth hN (coeffSmooth_pow hZ 2) k (hnk _) hu hv i

#print axioms trueFamily_smooth
end
end MF01.General
