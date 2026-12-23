module

public import LocalFlags.Readings

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open IsLocalRing

variable {K L : Type} [Field K] [Field L] {B : ValuationSubring K} {f : K[X]}
  {D : Finset ℕ} {V W : Space K} {v u : ℕ → K[X]} {z : ℕ}

lemma remainder (h : Table B W (insert z D) u) (mem : f ∈ W)
    (zero : ∀ i ∈ D, f.coeff i = 0) (inc : IntegralCoeffs B f)
    (j : ℕ) (hi : z < j) : f.coeff j ∈ B.nonunits := by
  have he := congrArg (fun p : K[X] => p.coeff j) (h.recover mem)
  change (assemble (insert z D) u f.coeff).coeff j = f.coeff j at he
  rw [←he,assemble,finsetSum_coeff]
  apply sum_small
  intro i hm
  rw [smul_eq_C_mul,coeff_C_mul]
  rcases Finset.mem_insert.mp hm with rfl|hd
  · exact small_mul (inc _) (h.smaller _ hm _ hi)
  rw [zero i hd,zero_mul]
  exact B.nonunits.zero_mem

lemma high_fits (h : Table B V D v) (ext : Table B W (insert z D) u)
    (le : V ≤ W) (inc : IntegralCoeffs B f) (mem : f ∈ W) (j : ℕ) (lt : z < j) :
    Fits D (rows h) (reducePoly inc) j := by
  rw [Fits,coeff_reduce,←read_assemble,red_eq,←coeff_sub]
  apply remainder ext (W.sub_mem mem (le (h.assembled _))) _ (inc.sub (visible h inc)) j lt
  intro i hi
  rw [coeff_sub,h.readback _ hi,sub_self]

lemma fits_degree {w : D → ℕ → L} {p : L[X]}
    (tri : ∀ i : D, ∀ j, i.val < j → w i j = 0)
    (nz : p ≠ 0) (ok : Fits D w p p.natDegree) : p.natDegree ∈ D := by
  by_contra bad
  have live : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr nz
  refine live (ok.trans (Finset.sum_eq_zero ?_))
  intro i _
  rcases lt_or_ge i.val p.natDegree with sm|big
  · rw [tri _ _ sm,mul_zero]
  have strict : p.natDegree < i.val :=
    lt_of_le_of_ne big (fun eq => bad (eq.symm ▸ i.property))
  rw [coeff_eq_zero_of_natDegree_lt strict,zero_mul]

variable [CharZero L] {p : L[X]} {w : D → ℕ → L}

lemma vary_fits (d : Diff L) (hold : ∀ i j, d (w i j) = 0) (j : ℕ)
    (h : Fits D w p j) : Fits D w (vary d p) j := by
  rw [Fits,coeff_vary,h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_vary,d.leibniz,hold,smul_zero,zero_add,smul_eq_mul,mul_comm]

lemma vary_zero (d : Diff L) (hold : ∀ i j, d (w i j) = 0)
    (h : ∀ j, Fits D w p j) (zero : ∀ i : D, d (p.coeff i.val) = 0) : vary d p = 0 := by
  ext j
  rw [vary_fits d hold j (h j),coeff_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_vary,zero,zero_mul]

end
end MultiplicationBudget.LocalFlags
