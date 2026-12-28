module
public import MatrixCertificates.MultiplicationScaling

@[expose] public section

/-! Central case of Proposition 6.12. The second product with head degree 28
    gives a power of degree 24 after subtracting the first. -/
namespace JetWords.LowPlane
open MultiplicationBudget Polynomial
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000

private theorem step {V : Space ℝ} {k : ℕ} {p f g : ℝ[X]} (h : f ∈ V) (l : g ∈ V)
    (rest : ∀ W : Space ℝ, V ≤ W → f*g ∈ W → Computes W k p) :
    Computes V (k+1) p := by
  refine .gate h l (rest _ le_sup_left ?_)
  exact Submodule.mem_sup_right (Submodule.subset_span (by simp))

private theorem monomial {V : Space ℝ} {i j k : ℕ} {p : ℝ[X]}
    (h : (X : ℝ[X])^i ∈ V) (l : (X : ℝ[X])^j ∈ V)
    (rest : ∀ W : Space ℝ, V ≤ W → (X : ℝ[X])^(i+j) ∈ W → Computes W k p) :
    Computes V (k+1) p := by
  refine step h l ?_
  intro W incl gate
  exact rest W incl (by rw [pow_add]; exact gate)

theorem monomial_chain (a b c d : ℝ) :
    Computes (inputs ℝ) 8
      (X^56 + a • (X^24 : ℝ[X]) + b • X^2 + c • X + d • (1 : ℝ[X])) := by
  have hx : (X : ℝ[X])^1 ∈ inputs ℝ := by
    rw [pow_one]
    exact Submodule.subset_span (by simp)
  have one : (1 : ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
  refine monomial hx hx ?_
  intro V2 i2 x2
  refine monomial x2 x2 ?_
  intro V4 i4 x4
  refine monomial x4 (i4 (i2 hx)) ?_
  intro V5 i5 x5
  refine monomial x5 x5 ?_
  intro V10 i10 x10
  refine monomial x10 (i10 (i5 x4)) ?_
  intro V14 i14 x14
  refine monomial x14 x14 ?_
  intro V28 i28 x28
  have addend := V28.add_mem (i28 x14) (i28 (i14 x10))
  refine step (i28 x14) addend ?_
  intro V24 i24 product
  have x24 : (X : ℝ[X])^24 ∈ V24 := by
    have eq : (X : ℝ[X])^14 * (X^14+X^10) - X^28 = X^24 := by ring
    rw [← eq]
    exact V24.sub_mem product (i24 x28)
  refine monomial (i24 x28) (i24 x28) ?_
  intro V56 i56 x56
  have all : V2 ≤ V56 := i4.trans (i5.trans (i10.trans (i14.trans (i28.trans (i24.trans i56)))))
  have x1 : (X : ℝ[X]) ∈ V56 := by simpa only [pow_one] using all (i2 hx)
  exact .finish (V56.add_mem (V56.add_mem (V56.add_mem
    (V56.add_mem x56 (V56.smul_mem a (i56 x24))) (V56.smul_mem b (all x2)))
      (V56.smul_mem c x1)) (V56.smul_mem d (all (i2 one))))

theorem monomial_low (a b c : ℝ) :
    Computes (inputs ℝ) 8
      (X^56 + a • (X^2 : ℝ[X]) + b • X + c • (1 : ℝ[X])) := by
  simpa only [zero_smul,add_zero] using monomial_chain 0 a b c

#print axioms monomial_chain
#print axioms monomial_low
end
end JetWords.LowPlane
