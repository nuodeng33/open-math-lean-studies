module

public import HistoryIndex.Insertion

/-! A second quadratic is redundant. Unequal positive powers cannot give an old degree. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

variable {V : State} {j i a b : ℕ} {p f g : Poly}

/-- The actual state and actual operands of a marked insertion. -/
structure Step (j a b : ℕ) (U : State) (f g : Poly) : Prop where
  pre : Walk (inputs ℝ) (doubles 1 j) U
  left : f ∈ U
  right : g ∈ U
  da : f.natDegree=a
  db : g.natDegree=b
  ord : a≤b

lemma all_quadratics (hj : 1≤j) (run : Walk (inputs ℝ) (doubles 1 j) V)
    (deg : p.natDegree≤2) : p ∈ V := by
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨f,hf,g,hg,df,dg,_,rest⟩ := walk_cons_iff.mp run
    let r := f*g
    have dr : r.natDegree = 2 := by
      rw [show r=f*g from rfl,degree_sum f g (by omega) (by omega),df,dg]
    have rn : r ≠ 0 := by intro eq; rw [eq,natDegree_zero] at dr; omega
    have hn : r.coeff 2 ≠ 0 := by
      rw [← dr,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr rn
    let c := p.coeff 2 / r.coeff 2
    have low : (p-C c*r).natDegree≤1 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [coeff_sub,coeff_C_mul]
      rcases (show 2≤m by omega).eq_or_lt with rfl|lt
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
      rw [coeff_eq_zero_of_natDegree_lt (deg.trans_lt lt),
          coeff_eq_zero_of_natDegree_lt (dr.trans_lt lt),mul_zero,sub_zero]
    have old : p-C c*r ∈ inputs ℝ := by
      have hx : (X : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
      have ho : (1 : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
      rw [eq_X_add_C_of_natDegree_le_one low]
      exact (inputs ℝ).add_mem (by rw [←smul_eq_C_mul]; exact (inputs ℝ).smul_mem _ hx)
        (by simpa [smul_eq_C_mul] using (inputs ℝ).smul_mem ((p-C c*r).coeff 0) ho)
    have hr : r∈V := rest.le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hc : C c*r∈V := by rw [←smul_eq_C_mul]; exact V.smul_mem c hr
    simpa using V.add_mem (run.le old) hc

theorem Step.constant (step : Step j 0 b V f g) : f*g∈V := by
  rw [eq_C_of_natDegree_eq_zero step.da,←smul_eq_C_mul]
  exact V.smul_mem _ step.right

theorem Step.quadratic (step : Step j 1 1 V f g) (hj : 1≤j) : f*g∈V :=
  all_quadratics hj step.pre
    ((natDegree_mul_le ..).trans (by rw [step.da,step.db]))

lemma between_powers (pre : Walk (inputs ℝ) (doubles 1 j) V) (hb : b=2^i)
    (lo : b<p.natDegree) (hi : p.natDegree<2*b) : p∉V := by
  intro hp
  obtain ⟨k,_,eq⟩ := doubled_degrees pre hp (by omega)
  rcases le_or_gt k i with le|lt
  · have := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤k from lt)
  rw [pow_succ'] at h
  omega

theorem Step.old_necessary (step : Step j a b V f g) (mem : f*g∈V) :
    a=0 ∨ a=b ∧ a+b≤2^j := by
  by_cases hz : a=0
  · exact .inl hz
  have df := step.da
  have dg := step.db
  have ord := step.ord
  have hd : (f*g).natDegree=a+b := by
    rw [degree_sum f g (by omega) (by omega),df,dg]
  have bd : Bound V (2^j) := by simpa [doubles_length] using step.pre.bound inputs_bound
  refine .inr ⟨?_,hd.symm.trans_le (bd _ mem)⟩
  obtain ⟨i,_,di⟩ := doubled_degrees step.pre step.right (by omega)
  by_contra ne
  exact between_powers step.pre (dg.symm.trans di)
    (by omega : b < (f*g).natDegree) (by omega) mem

theorem Step.new_necessary (step : Step j a b V f g) (ok : Extra j a b) (mem : f*g∉V) :
    0<a ∧ 1<b := by
  have pos : 0<a := by
    by_contra! small
    obtain rfl := Nat.eq_zero_of_le_zero small
    exact mem step.constant
  have ord := step.ord
  refine ⟨pos,?_⟩
  by_contra! small
  obtain rfl : a=1 := by omega
  obtain rfl : b=1 := by omega
  have hj : 1≤j := by
    by_contra! h
    obtain rfl : j=0 := by omega
    have := ok.low
    norm_num at this
  exact mem (step.quadratic hj)

end
end MultiplicationBudget.Histories.Index
