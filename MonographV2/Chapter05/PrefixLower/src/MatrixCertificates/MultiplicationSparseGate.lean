module

public import MatrixCertificates.MultiplicationUpperDegrees
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

/-! Justification for replacing the two variable factors of a new gate by
free coefficients only at the uncovered degrees of its low-order correction. -/
namespace MultiplicationBudget.SparseGate
open Polynomial MultiplicationBudget.Normal
noncomputable section
variable {K : Type*} [Field K]

theorem monic_of_pivot {bs : List K[X]} {ds : List ℕ} (c : Compatible bs ds)
    {k : ℕ} (hk : k ∈ ds) : ∃ a ∈ spanList bs, a.Monic ∧ a.natDegree=k := by
  induction c with
  | nil =>
    obtain rfl : k=0 := by simpa using hk
    exact ⟨1,one_mem _,monic_one,by simp⟩
  | cons h b hm hd ih =>
    rcases List.mem_append.mp hk with old|new
    · obtain ⟨f,hf,m,d⟩ := ih old
      exact ⟨f,tail_le _ _ hf,m,d⟩
    · exact ⟨b,head_mem _ _,hm,(List.mem_singleton.mp new).symm⟩

def gaps (m : ℕ) (ds : List ℕ) := (Finset.range (m+1)).filter (·∉ds)

def U (m : ℕ) (bs : List K[X]) (ds : List ℕ) :=
  spanList bs ⊔ Submodule.span K (Set.range fun k : gaps m ds=>(X:K[X])^(k:ℕ))

theorem corrected_mem {bs : List K[X]} {ds : List ℕ} (c : Compatible bs ds)
    (m : ℕ) {p : K[X]} (hp : p.natDegree ≤ m) : p ∈ U m bs ds := by
  let u := U m bs ds
  have old : spanList bs ≤ u := le_sup_left
  have has (k : ℕ) (hk : k≤m) : ∃ f ∈ u, f.Monic ∧ f.natDegree=k := by
    by_cases h : k∈ds
    · obtain ⟨f,hf,hm,hd⟩ := monic_of_pivot c h
      exact ⟨f,old hf,hm,hd⟩
    · have mem : k ∈ gaps m ds := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
      exact ⟨X^k,Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k,mem⟩,rfl⟩),
        monic_X_pow k, natDegree_X_pow k⟩
  have all (n : ℕ) : n≤m → ∀ w : K[X], w.natDegree≤n → w ∈ u := by
    induction n with
    | zero =>
      intro _ w hw
      rw [eq_C_of_natDegree_le_zero hw]
      exact old (c_mem ..)
    | succ n ih =>
      intro hn w hw
      by_cases small : w.natDegree≤n
      · exact ih (by omega) w small
      have hd : w.natDegree=n+1 := by omega
      obtain ⟨f,hf,monic,df⟩ := has (n+1) hn
      let a := C w.leadingCoeff*f
      have ha : a ∈ u := by simpa [a,←smul_eq_C_mul] using u.smul_mem w.leadingCoeff hf
      have smaller : (w-a).natDegree ≤ n := by
        apply natDegree_le_iff_coeff_eq_zero.mpr
        intro j hj
        rw [coeff_sub,show a.coeff j=w.leadingCoeff*f.coeff j by simp [a,coeff_C_mul]]
        by_cases eq : j=n+1
        · subst j
          have ew : w.coeff (n+1)=w.leadingCoeff := hd ▸ (coeff_natDegree (p:=w))
          have ef : f.coeff (n+1)=1 := df ▸ (coeff_natDegree (p:=f)).trans monic.leadingCoeff
          rw [ew,ef,mul_one,sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<j),
              coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree<j),mul_zero,sub_zero]
      simpa using u.add_mem (ih (by omega) (w-a) smaller) ha
  exact all m le_rfl p hp

/-- Only as many coefficients as there are missing powers through m are
needed. No divisions by parameter-dependent pivots occur in the new chart. -/
theorem correction_parameters {bs : List K[X]} {ds : List ℕ} (c : Compatible bs ds)
    (m : ℕ) (p : K[X]) (h : p.natDegree≤m) :
    ∃ old ∈ spanList bs, ∃ a : gaps m ds → K,
      p = old + ∑ k : gaps m ds, a k • (X:K[X])^(k:ℕ) := by
  have hm := corrected_mem c m h
  obtain ⟨old,ho,e,he,rfl⟩ := Submodule.mem_sup.mp hm
  obtain ⟨weight,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp he
  exact ⟨old,ho,weight,rfl⟩

def changeHeight (ds : List ℕ) (i j : ℕ) :=
  max (ds[i-1]?.getD 0+ds[j]?.getD 0) (ds[i]?.getD 0+ds[j-1]?.getD 0)

private theorem empty_linear (bs : List K[X]) : linearPart bs [] = 0 := by cases bs <;> rfl

theorem perturbHeight {bs : List K[X]} {ds : List ℕ} (c : Compatible bs ds)
    {i : ℕ} (hi : i≤bs.length) (xs : List K) :
    (factor bs i xs-factor bs i []).natDegree ≤ ds[i-1]?.getD 0 := by
  induction c generalizing i with
  | nil => simp [Normal.factor]
  | @cons bs ds c b hb hd ih =>
    by_cases smaller : i≤bs.length
    · rw [factor_tail _ _ smaller,factor_tail _ _ smaller,List.getElem?_append_left
        (show i-1<ds.length by rw [c.length_eq];omega)]
      exact ih smaller
    · obtain rfl : i=bs.length+1 := by simpa using (show i=bs.length+1 by simp at hi;omega)
      rw [factor_top,factor_top,empty_linear,add_zero,add_sub_cancel_left]
      rw [List.getElem?_append_left (by rw [c.length_eq];omega)]
      simpa [List.getLast?_eq_getElem?,c.length_eq] using
        c.span_degree_le (linearPart_mem bs xs)

theorem product_correction_height {bs : List K[X]} {ds : List ℕ} (c : Compatible bs ds)
    {i j : ℕ} (hi : i≤bs.length) (hj : j≤bs.length) (xs ys : List K) :
    (factor bs i xs * factor bs j ys - factor bs i [] * factor bs j []).natDegree ≤
      changeHeight ds i j := by
  rw [show factor bs i xs * factor bs j ys - factor bs i [] * factor bs j [] =
      (factor bs i xs-factor bs i [])*factor bs j ys +
      factor bs i []*(factor bs j ys-factor bs j []) by ring]
  apply (natDegree_add_le ..).trans
  apply max_le_max
  · exact (natDegree_mul_le ..).trans (Nat.add_le_add
      (perturbHeight c hi xs) (c.factor_spec hj ys).2.le)
  · exact (natDegree_mul_le ..).trans (Nat.add_le_add
      (c.factor_spec hi []).2.le (perturbHeight c hj ys))

/-- Cover a normalized product modulo old generators by a correction using
only the missing monomial powers up through its highest varying term. -/
theorem product_gap_parameters {bs : List K[X]} {ds : List ℕ} (c : Compatible bs ds)
    {i j : ℕ} (hi : i≤bs.length) (hj : j≤bs.length) (xs ys : List K) :
    ∃ old ∈ spanList bs, ∃ a : gaps (changeHeight ds i j) ds → K,
      factor bs i xs * factor bs j ys =
        old + (factor bs i [] * factor bs j [] +
          ∑ k : gaps (changeHeight ds i j) ds, a k • (X:K[X])^(k:ℕ)) := by
  obtain ⟨z,hz,w,e⟩ := correction_parameters c _ _
    (product_correction_height c hi hj xs ys)
  exact ⟨z,hz,w,by linear_combination e⟩

end
end MultiplicationBudget.SparseGate
