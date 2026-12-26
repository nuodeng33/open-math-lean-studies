module

public import MatrixCertificates.MultiplicationNormalizedFactors

@[expose] public section

/-! A newest-first monic echelon basis is compatible with its increasing
list of degrees, written oldest first with an initial zero for the scalar. -/
namespace MultiplicationBudget.Normal
open Polynomial

variable {K : Type*} [Field K]

inductive Compatible : List K[X] → List ℕ → Prop
  | nil : Compatible [] [0]
  | cons {bs ds} (tail : Compatible bs ds) (b : K[X]) (monic : b.Monic)
      (larger : ds.getLast?.getD 0 < b.natDegree) :
      Compatible (b :: bs) (ds ++ [b.natDegree])

theorem compatible_start : Compatible ([Polynomial.X] : List K[X]) [0,1] := by
  simpa using Compatible.cons Compatible.nil (X : K[X]) monic_X (by simp)

namespace Compatible
variable {bs : List K[X]} {ds : List ℕ}

theorem length_eq (h : Compatible bs ds) : ds.length = bs.length+1 := by
  induction h with
  | nil => rfl
  | cons h b hm hg ih => simp [ih]

theorem zero_mem (h : Compatible bs ds) : 0 ∈ ds := by
  induction h with
  | nil => simp
  | cons h b _ _ ih => exact List.mem_append_left _ ih

theorem mem_le_last (h : Compatible bs ds) {k : ℕ} (hk : k ∈ ds) :
    k ≤ ds.getLast?.getD 0 := by
  induction h with
  | nil => simpa using hk
  | cons h b hm hg ih =>
      simp only [List.getLast?_append, List.getLast?_singleton]
      rw [List.mem_append] at hk
      rcases hk with hk|hk
      · exact (ih hk).trans hg.le
      · exact (List.mem_singleton.mp hk).le

theorem lookup_zero (h : Compatible bs ds) : ds[0]?.getD 0 = 0 := by
  induction h with
  | nil => rfl
  | cons h b hm hg ih =>
    rw [List.getElem?_append_left (by rw [h.length_eq]; omega)]
    exact ih

theorem degree_le_last (h : Compatible bs ds) {k : ℕ} (hk : k ∈ ds) :
    k ≤ ds.getLast?.getD 0 := h.mem_le_last hk
theorem lookup_le (h : Compatible bs ds) {i : ℕ} (hi : i ≤ bs.length) :
    ds[i]?.getD 0 ≤ ds.getLast?.getD 0 := by
  have hl : i < ds.length := by rw [h.length_eq]; omega
  rw [List.getElem?_eq_getElem hl, Option.getD_some]
  exact h.mem_le_last (List.getElem_mem hl)

private theorem span_tail_split {p b : K[X]} (hp : p ∈ spanList (b::bs)) :
    ∃ v ∈ spanList bs, ∃ c : K, p = v + c • b := by
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨v, hv, c, rfl⟩

theorem span_degree_mem (h : Compatible bs ds) {p : K[X]} (hp : p ∈ spanList bs) :
    p.natDegree ∈ ds := by
  induction h generalizing p with
  | nil =>
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hp
    simp [smul_eq_C_mul]
  | cons h b hm hg ih =>
    obtain ⟨v,hv,c,rfl⟩ := span_tail_split hp
    by_cases hc : c = 0
    · simpa [hc] using List.mem_append_left [b.natDegree] (ih hv)
    · have dsb : (c • b).natDegree = b.natDegree := by rw [smul_eq_C_mul,natDegree_C_mul hc]
      have lt : v.natDegree < (c • b).natDegree := by
        rw [dsb]; exact lt_of_le_of_lt (h.mem_le_last (ih hv)) hg
      rw [natDegree_add_eq_right_of_natDegree_lt lt,dsb]; simp

theorem span_degree_le (h : Compatible bs ds) {p : K[X]} (hp : p ∈ spanList bs) :
    p.natDegree ≤ ds.getLast?.getD 0 := h.mem_le_last (h.span_degree_mem hp)

theorem factor_spec (h : Compatible bs ds) {i : ℕ} (hi : i ≤ bs.length) (xs : List K) :
    (factor bs i xs).Monic ∧ (factor bs i xs).natDegree = ds[i]?.getD 0 := by
  induction h generalizing i with
  | nil =>
    obtain rfl : i=0 := by simpa using hi
    simp [factor]
  | @cons bs ds h b hm hg ih =>
    by_cases smaller : i ≤ bs.length
    · rw [factor_tail _ _ smaller, List.getElem?_append_left (by rw [h.length_eq]; omega)]
      exact ih smaller
    · obtain rfl : i = bs.length+1 := by simp at hi; omega
      rw [factor_top, List.getElem?_append_right (by rw [h.length_eq])]
      have lt : (linearPart bs xs).natDegree < b.natDegree :=
        lt_of_le_of_lt (h.span_degree_le (linearPart_mem bs xs)) hg
      exact ⟨hm.add_of_left (degree_lt_degree lt), by simp [natDegree_add_eq_left_of_natDegree_lt lt,h.length_eq]⟩

theorem product_degree (h : Compatible bs ds) {i j : ℕ} (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (xs ys : List K) :
    (factor bs i xs * factor bs j ys).natDegree = PivotCount.deg ds ⟨i,j⟩ := by
  obtain ⟨hm,hd⟩ := h.factor_spec hi xs
  obtain ⟨hn,he⟩ := h.factor_spec hj ys
  rw [natDegree_mul hm.ne_zero hn.ne_zero,hd,he]; rfl

theorem product_compat (h : Compatible bs ds) {i j : ℕ} (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (xs ys : List K) (grow : ds.getLast?.getD 0 < PivotCount.deg ds ⟨i,j⟩) :
    Compatible (factor bs i xs * factor bs j ys :: bs) (ds ++ [PivotCount.deg ds ⟨i,j⟩]) := by
  rw [← h.product_degree hi hj xs ys] at grow ⊢
  exact .cons h _ ((h.factor_spec hi xs).1.mul (h.factor_spec hj ys).1) grow

theorem product_span_bound (h : Compatible bs ds) {i j : ℕ} (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (xs ys : List K) (nongrow : PivotCount.deg ds ⟨i,j⟩ ≤ ds.getLast?.getD 0)
    {p : K[X]} (hp : p ∈ spanList (factor bs i xs * factor bs j ys :: bs)) :
    p.natDegree ≤ ds.getLast?.getD 0 := by
  obtain ⟨v,hv,c,rfl⟩ := span_tail_split hp
  apply (natDegree_add_le ..).trans
  apply max_le (h.span_degree_le hv)
  exact (natDegree_smul_le c _).trans ((h.product_degree hi hj xs ys).le.trans nongrow)

end Compatible

theorem remaining_bound {V : Space K} {n : ℕ} {p : K[X]} (prog : Computes V n p)
    (B : ℕ) (hb : ∀ v ∈ V, v.natDegree ≤ B) : p.natDegree ≤ 2^n*B := by
  induction prog generalizing B with
  | finish hp => simpa using hb _ hp
  | @gate V n p f g hf hg rest ih =>
    have hb' : ∀ v ∈ V ⊔ Submodule.span K {f*g}, v.natDegree ≤ 2*B := by
      intro v hv
      obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
      apply (natDegree_add_le ..).trans
      exact max_le (by have := hb y hy; omega) ((natDegree_smul_le c _).trans
        (natDegree_mul_le.trans (by have := hb f hf; have := hb g hg; omega)))
    simpa only [pow_succ,Nat.mul_assoc] using ih (2*B) hb'

end MultiplicationBudget.Normal
