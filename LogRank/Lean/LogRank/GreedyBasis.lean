module

public import LogRank.GreedyRate

/-! A failure to build a long, independent list with a high
survival weight already gives a large low-rank row strip. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Greedy

open Finset
variable {X Y Z : Type} [Finite Y] {S : Finset X} {b k : ℕ}

def spanRows (M : Matrix X Y ℝ) (A : Finset X) : Submodule ℝ (Y → ℝ) :=
  Submodule.span ℝ (Set.range ((M.submatrix (Subtype.val : ↥A → X) id).row))

def rrank (M : Matrix X Y ℝ) (A : Finset X) : ℕ :=
  (M.submatrix (Subtype.val : ↥A → X) id).rank

theorem spanRows_dim (M : Matrix X Y ℝ) (A : Finset X) :
    Module.finrank ℝ (spanRows M A) = rrank M A :=
  Matrix.finrank_span_range_row _

omit [Finite Y] in
theorem rrank_card (M : Matrix X Y ℝ) (A : Finset X) :
    rrank M A ≤ A.card :=
  (Matrix.rank_le_card_height _).trans (Fintype.card_coe A).le

omit [Finite Y] in
theorem mem_span (M : Matrix X Y ℝ) {A : Finset X} {i : X} (hi : i ∈ A) :
    M.row i ∈ spanRows M A :=
  Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩

omit [Finite Y] in
theorem span_le (M : Matrix X Y ℝ) {A B : Finset X}
    (h : ∀ i ∈ A, M.row i ∈ spanRows M B) :
    spanRows M A ≤ spanRows M B := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h _ i.property

theorem rrank_insert [DecidableEq X] (M : Matrix X Y ℝ) (A : Finset X)
    (x : X) (hx : M.row x ∉ spanRows M A) :
    rrank M A < rrank M (insert x A) := by
  rw [← spanRows_dim,← spanRows_dim]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (span_le M (fun i hi => mem_span M (mem_insert_of_mem hi))) ?_
  intro hl
  exact hx (hl (mem_span M (mem_insert_self x A)))

/-- When no half-set of the given row domain fits within k-1 dimensions,
at least half the rows are available at every step before rank k. -/
theorem available (M : Matrix X Y ℝ)
    (h : ∀ A ⊆ S, S.card ≤ 2*A.card → k ≤ rrank M A)
    (I : Finset X) (hi : I.card < k) :
    ∃ U ⊆ S, S.card ≤ 2*U.card ∧ ∀ x ∈ U, M.row x ∉ spanRows M I := by
  classical
  let p (x : X) := M.row x ∈ spanRows M I
  let A := S.filter p
  let U := S.filter fun x => ¬ p x
  have he : A.card + U.card = S.card := card_filter_add_card_filter_not _
  refine ⟨U,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2⟩
  by_contra! ha
  have hs := h A (filter_subset _ _) (by omega)
  have hr : rrank M A ≤ rrank M I := by
    rw [← spanRows_dim,← spanRows_dim]
    exact Submodule.finrank_mono (span_le M fun i hi => (mem_filter.mp hi).2)
  exact hi.not_ge (hs.trans (hr.trans (rrank_card M I)))

/-- A potential that already accounts for the number of rows still to add. -/
def potential (w : X → Z → ℝ) (S : Finset X) (T : Finset Z) (I : Finset X)
    (n : ℕ) : ℝ :=
  ∑ y ∈ T, (∏ i ∈ I, w i y) * rate w S y ^ n

theorem grow (M : Matrix X Y ℝ) (w : X → Z → ℝ) (T : Finset Z)
    (hw : ∀ x y, 0 ≤ w x y) (hw' : ∀ x y, w x y ≤ 1) (hs : S.Nonempty)
    (h : ∀ A ⊆ S, S.card ≤ 2*A.card → k ≤ rrank M A)
    (n : ℕ) (I : Finset X) (hi : I ⊆ S) (hc : I.card+n ≤ k) :
    ∃ A ⊆ S, rrank M I + n ≤ rrank M A ∧
      potential w S T I n ≤ ∑ y ∈ T, ∏ i ∈ A, w i y := by
  classical
  induction n generalizing I with
  | zero => exact ⟨I,hi,by simp,by simp [potential]⟩
  | succ n ih =>
    obtain ⟨U,hu,hh,hd⟩ := available M h I (by omega)
    let p (y : Z) := (∏ i ∈ I, w i y) * rate w S y ^ n
    obtain ⟨x,hx,hp⟩ := rate_step w hw hw' S U T hs hu hh p
      (fun y => mul_nonneg (prod_nonneg fun i _ => hw i y) (pow_nonneg (rate_nonneg _ _ _) _))
    have hni : x ∉ I := fun h' => hd x hx (mem_span M h')
    obtain ⟨A,ha,hr,he⟩ := ih (insert x I) (insert_subset (hu hx) hi)
      (by rw [card_insert_of_notMem hni]; omega)
    refine ⟨A,ha,by have := rrank_insert M I x (hd x hx); omega, le_trans ?_ he⟩
    unfold potential
    convert hp using 1
    · apply sum_congr rfl
      intro y _
      unfold p
      ring
    · apply sum_congr rfl
      intro y _
      rw [prod_insert hni]
      exact mul_assoc _ _ _

/-- Any collection of soft acceptance weights permits a choice with
total acceptance at least 2^(-4b) of the initial column count. -/
theorem select (M : Matrix X Y ℝ) (w : X → Z → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hw' : ∀ x y, w x y ≤ 1)
    {T : Finset Z} (hs : S.Nonempty) (ht : T.Nonempty)
    (h : ∀ A ⊆ S, S.card ≤ 2*A.card → k ≤ rrank M A)
    {r : ℕ} (hr : 0 < r) (hk : k ≤ r) (hb : 4*b ≤ r)
    (he : (r:ℝ) * (∑ x ∈ S, ∑ y ∈ T, (1 - w x y)) ≤ b*(S.card:ℝ)*T.card) :
    ∃ A ⊆ S, k ≤ rrank M A ∧
      (T.card:ℝ) ≤ 2^(4*b) * (∑ y ∈ T, ∏ i ∈ A, w i y) := by
  let δ := (b:ℝ) / r
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have hd : 4*δ ≤ 1 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ hp, one_mul]
    exact_mod_cast hb
  have hk' : (k:ℝ) * δ ≤ b := by
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm (k:ℝ)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  have hpow := cost_of_mean (show 0 ≤ δ by unfold δ; positivity) hd hk'
  have hi := rate_total w hs ht hd (by
    unfold δ
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm _ (r:ℝ)]
    exact he) k
  obtain ⟨A,ha,ha',hwA⟩ := grow M w T hw hw' hs h k ∅ (empty_subset _) (by simp)
  simp only [potential,prod_empty,one_mul] at hwA
  refine ⟨A,ha,by omega,?_⟩
  calc
    _ = (T.card:ℝ) * 1 := (mul_one _).symm
    _ ≤ T.card * (2^(4*b) * (1-2*δ)^k) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2^(4*b) * (T.card * (1-2*δ)^k) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hi.trans hwA) (by positivity)

end LogRank.Greedy
