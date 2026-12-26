module

public import StableProfiles.DevPrice
public import StableProfiles.RimPrice

@[expose] public section
namespace MultiplicationBudget.StableProfiles
open ReverseBounds LocalFlags Finset MeasureTheory
noncomputable section

/-- A subsequence with its original time indices and the actual
old pivots at each selected time. Costs may be any real upper bounds. -/
structure Sample where
  s : Finset ℕ
  g : ℕ → Row
  old : ℕ → Finset ℕ
  c : ℕ → ℝ
  fresh : ∀ i ∈ s, (g i).z ∉ old i
  prior : ∀ i ∈ s, ∀ j ∈ s, j < i → (g j).z ∈ old i
  paid : ∀ i ∈ s, (cost (old i) (g i).a (g i).z : ℝ) ≤ c i

namespace Sample

def pre (P : Sample) (i : ℕ) := P.s.filter fun j => j < i
def post (P : Sample) (i : ℕ) := P.s.filter fun j => i < j
def S (P : Sample) (i : ℕ) := P.c i - 2*∑ j ∈ P.pre i, (P.g i).E (P.g j)
def Q (P : Sample) (i : ℕ) :=
  (P.s.filter fun j => |(P.g i).y-(P.g j).y| ≤ 2).card
def N (P : Sample) := (P.s.card : ℝ)

variable (P : Sample) {i j : ℕ}

lemma before : j ∈ P.pre i ↔ j ∈ P.s ∧ j < i := mem_filter
lemma after : j ∈ P.post i ↔ j ∈ P.s ∧ i < j := mem_filter

lemma pre_sub (i : ℕ) : P.pre i ⊆ P.s := filter_subset ..
lemma post_sub (i : ℕ) : P.post i ⊆ P.s := filter_subset ..

lemma separate : Set.InjOn (fun i => (P.g i).z) ↑P.s := by
  intro i hi j hj eq
  change (P.g i).z = (P.g j).z at eq
  rcases lt_trichotomy i j with h|h|h
  · exact (P.fresh j hj (eq ▸ P.prior j hj i hi h)).elim
  · exact h
  exact (P.fresh i hi (eq.symm ▸ P.prior i hi j hj h)).elim

lemma pay (hi : i ∈ P.s) {w : Row → ℝ} (h : (P.g i).Price w) :
    2*∑ j ∈ P.pre i, w (P.g j) ≤ P.c i := by
  apply le_trans _ (P.paid i hi)
  apply h.sum_bound _ P.g (P.separate.mono (P.pre_sub i))
  intro j hj
  obtain ⟨mem,ord⟩ := P.before.mp hj
  exact P.prior i hi j mem ord

theorem rim_bound (hi : i ∈ P.s) :
    2*∑ j ∈ P.pre i, (P.g i).G (P.g j) ≤ P.S i := by
  have h := P.pay hi (P.g i).rim_price
  rw [sum_add_distrib] at h
  unfold S
  linarith only [h]

lemma slack (hi : i ∈ P.s) : 0 ≤ P.S i :=
  le_trans (mul_nonneg (by norm_num)
    (sum_nonneg (fun _ _ => Row.G_nonneg ..))) (P.rim_bound hi)

lemma total_toll (i : ℕ) : ∑ j ∈ P.s, (P.g i).toll (P.g j) = (P.g i).h * P.Q i := by
  unfold Row.toll Q
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem deviation_bound (hi : i ∈ P.s) :
    ∑ j ∈ P.pre i, (P.g i).excess (P.g j) ≤ P.S i+2*(P.g i).h*P.Q i := by
  have h := P.pay hi (P.g i).deviation_price
  unfold Row.fee at h
  rw [sum_sub_distrib,sum_add_distrib,←sum_div] at h
  have le := sum_le_sum_of_subset_of_nonneg (P.pre_sub i)
    (f := fun j => (P.g i).toll (P.g j)) (fun _ _ _ => Row.toll_nonneg ..)
  rw [P.total_toll] at le
  unfold S
  linarith only [h,le]

end Sample

end
end MultiplicationBudget.StableProfiles
