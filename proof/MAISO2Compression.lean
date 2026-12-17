module

public import Mathlib.Tactic
public import Mathlib.Analysis.Convex.StdSimplex

@[expose] public section

/-! A one-sided Carathéodory lemma. Preserve s linear moments and do
not decrease a linear score, using at most s+1 positive coordinates. -/
open Set
open scoped BigOperators Classical
namespace MAIS.O2.Sparse
noncomputable section
variable {I W : Type} [Fintype I] [Fintype W]

def supp (p : I → ℝ) : Finset I := Finset.univ.filter (fun i => 0 < p i)
@[simp] theorem mem_supp {p : I → ℝ} {i : I} : i ∈ supp p ↔ 0 < p i := by simp [supp]

theorem direction (v : I → W → ℝ) (l p : I → ℝ)
    (hk : Fintype.card W + 1 < (supp p).card) :
    ∃ f : I → ℝ, (∑ i, f i) = 0 ∧ (∀ w, ∑ i, f i * v i w = 0) ∧
      (∑ i, f i * l i) ≤ 0 ∧ (∀ i, f i ≠ 0 → 0 < p i) ∧ ∃ i, 0 < f i := by
  let c : I → Option W → ℝ := fun i w => w.elim 1 (v i)
  have hdep : ¬ LinearIndepOn ℝ c (↑(supp p) : Set I) := by
    intro h
    have h' : LinearIndependent ℝ (fun i : ↥(supp p) => c i) := h
    have hl := LinearIndependent.fintype_card_le_finrank h'
    simp only [Fintype.card_coe,Module.finrank_pi,Fintype.card_option] at hl
    exact hk.not_ge hl
  rw [linearIndepOn_finset_iff] at hdep
  push_neg at hdep
  obtain ⟨g,hg,j,hj,hne⟩ := hdep
  let a := if (∑ i ∈ supp p, g i * l i) ≤ 0 then (1:ℝ) else -1
  have ha : a ≠ 0 := by unfold a; split <;> norm_num
  let f := fun i => if i ∈ supp p then a * g i else 0
  have ht (w : Option W) : (∑ i, f i * c i w) = 0 := by
    have hw := congrFun hg w
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hw
    simp only [f,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_univ_mem,mul_assoc,← Finset.mul_sum]
    change a * (∑ i ∈ supp p, g i * c i w) = 0
    rw [hw,mul_zero]
  have hz : (∑ i, f i) = 0 := by simpa [c] using ht none
  refine ⟨f,hz,fun w => ht (some w),?_,?_,?_⟩
  · simp only [f,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_univ_mem,mul_assoc,← Finset.mul_sum]
    change a * (∑ i ∈ supp p, g i * l i) ≤ 0
    unfold a
    split <;> linarith
  · intro i hi
    by_contra hn
    exact hi (if_neg (mt mem_supp.mp hn))
  · by_contra! hn
    have hh := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hn i)).mp hz j (Finset.mem_univ _)
    exact (mul_ne_zero ha hne) (by simpa only [f,if_pos hj] using hh)

theorem reduce (v : I → W → ℝ) (l : I → ℝ) {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I)
    (hk : Fintype.card W + 1 < (supp p).card) :
    ∃ q ∈ stdSimplex ℝ I, (supp q).card < (supp p).card ∧
      (∀ w, ∑ i, q i * v i w = ∑ i, p i * v i w) ∧
      (∑ i, p i * l i) ≤ ∑ i, q i * l i := by
  obtain ⟨f,hz,hv,hl,hp',j,hj⟩ := direction v l p hk
  obtain ⟨i,hi,hmin⟩ := (supp f).exists_min_image (fun i => p i/f i) ⟨j,mem_supp.mpr hj⟩
  have hfi := mem_supp.mp hi
  have hpi := hp' i hfi.ne'
  let t := p i / f i
  have ht : 0 < t := div_pos hpi hfi
  let q := fun j => p j - t * f j
  have hq (k : I) : 0 ≤ q k := by
    apply sub_nonneg.mpr
    by_cases h : 0 < f k
    · exact (le_div_iff₀ h).mp (hmin k (mem_supp.mpr h))
    · exact (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp h)).trans (hp.1 k)
  have hs : supp q ⊆ supp p := by
    intro k h
    apply mem_supp.mpr
    by_cases e : f k = 0
    · simpa [q,e] using mem_supp.mp h
    · exact hp' k e
  have hqi : q i = 0 := by simp [q,t,div_mul_cancel₀ _ hfi.ne']
  refine ⟨q,⟨hq,?_⟩,Finset.card_lt_card ⟨hs,?_⟩,?_,?_⟩
  · simp only [q,Finset.sum_sub_distrib,← Finset.mul_sum,hz,hp.2,mul_zero,sub_zero]
  · intro h
    exact (mem_supp.mp (h (mem_supp.mpr hpi))).ne' hqi
  · intro w
    simp only [q,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,hv,mul_zero,sub_zero]
  · simp only [q,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
    linarith only [mul_nonpos_of_nonneg_of_nonpos ht.le hl]

theorem compress (v : I → W → ℝ) (l : I → ℝ) {p : I → ℝ} (hp : p ∈ stdSimplex ℝ I) :
    ∃ q ∈ stdSimplex ℝ I, (supp q).card ≤ Fintype.card W + 1 ∧
      (∀ w, ∑ i, q i * v i w = ∑ i, p i * v i w) ∧
      (∑ i, p i * l i) ≤ ∑ i, q i * l i := by
  by_cases h : (supp p).card ≤ Fintype.card W + 1
  · exact ⟨p,hp,h,fun _ => rfl,le_rfl⟩
  obtain ⟨q,hq,hk,hv,hl⟩ := reduce v l hp (lt_of_not_ge h)
  obtain ⟨r,hr,hrk,hrv,hrl⟩ := compress v l hq
  exact ⟨r,hr,hrk,fun w => (hrv w).trans (hv w),hl.trans hrl⟩
termination_by (supp p).card

#print axioms compress

end
end MAIS.O2.Sparse
