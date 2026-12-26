module

public import RollingFourier.AsymptoticNumerics
public import RollingFourier.EndToEndHelpers
public import RollingFourier.ProbBudget
public import CostWindows.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open Finset CutRanks Variations Specialization ProjectiveSections LocalFlags
open ActivationBudget
noncomputable section

/-- Available gates in `[start, stop)` with original loss at most `128 * K_real`. -/
def availGates {K : Type} [Field K] [CharZero K] (P : Route K) (K_real : ℝ)
    (start stop : ℕ) : Finset ℕ :=
  (Ico start stop).filter (fun i => (P.loss ⊤ i : ℝ) ≤ 128 * K_real)

/-- Deficiency predicate for a window `W` at cost scale `K_real` and candidate width `θ`,
matching `CostWindows.qualified` verbatim. -/
def isDeficient {K : Type} [Field K] [CharZero K] (P : Route K) (W : Finset ℕ)
    (K_real θ : ℝ) : Prop :=
  ((CostWindows.candidates W (fun i => (P.loss ⊤ i : ℝ)) K_real θ).card : ℝ) <
    θ * (W.card : ℝ) / 8

/-- Construct a `GateWindow` from any nonempty subset `S ⊆ Ico start stop`. -/
def gateWinFromFinset {K : Type} [Field K] [CharZero K] (P : Route K) (n : ℕ)
    (start stop : ℕ) (S : Finset ℕ) (hS_sub : S ⊆ Ico start stop) (hS_ne : S.Nonempty) :
    GateWindow P n where
  gate := fun i =>
    if hi : i < S.card then
      (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) - start
    else
      (stop - start) + (i - S.card)
  hg := by
    intro i j hij
    by_cases hi : i < S.card
    · by_cases hj : j < S.card
      · simp only [hi, hj, ↓reduceDIte]
        have hlt : (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) < (S.orderEmbOfFin rfl ⟨j, hj⟩ : ℕ) :=
          (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hij)
        have hge : start ≤ (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) :=
          (mem_Ico.1 (hS_sub (S.orderEmbOfFin_mem rfl ⟨i, hi⟩))).1
        omega
      · simp only [hi, hj, ↓reduceDIte]
        have hlt : (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) < stop :=
          (mem_Ico.1 (hS_sub (S.orderEmbOfFin_mem rfl ⟨i, hi⟩))).2
        have hge : start ≤ (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) :=
          (mem_Ico.1 (hS_sub (S.orderEmbOfFin_mem rfl ⟨i, hi⟩))).1
        omega
    · have hj : ¬ j < S.card := by omega
      simp only [hi, hj, ↓reduceDIte]
      omega
  N := S.card
  cut := stop - start
  warm := 0
  hgate := by
    intro i hi
    simp only [hi, ↓reduceDIte]
    have hmem := mem_Ico.1 (hS_sub (S.orderEmbOfFin_mem rfl ⟨i, hi⟩))
    omega
  hN := card_pos.2 hS_ne

lemma gateWinFromFinset_mem {K : Type} [Field K] [CharZero K] (P : Route K) (n : ℕ)
    (start stop : ℕ) (S : Finset ℕ) (hS_sub : S ⊆ Ico start stop) (hS_ne : S.Nonempty)
    {i : ℕ} (hi : i < (gateWinFromFinset P n start stop S hS_sub hS_ne).N) :
    start + (gateWinFromFinset P n start stop S hS_sub hS_ne).gate i ∈ S := by
  change i < S.card at hi
  change start + (if h : i < S.card then (S.orderEmbOfFin rfl ⟨i, h⟩ : ℕ) - start
    else (stop - start) + (i - S.card)) ∈ S
  simp only [hi, ↓reduceDIte]
  have hmem := S.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have hge : start ≤ (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) := (mem_Ico.1 (hS_sub hmem)).1
  have heq : start + ((S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) - start) =
      (S.orderEmbOfFin rfl ⟨i, hi⟩ : ℕ) := by omega
  rwa [heq]

/-- Candidate-window selection on a nonempty available window `W ⊆ availGates P K_real start stop`.
If `W` is non-deficient, selects `CostWindows.candidates W (loss) K_real θ`; otherwise falls back
to all of `W` and returns the `isDeficient` witness. -/
theorem selectWindow {K : Type} [Field K] [CharZero K] (P : Route K) (n : ℕ)
    (start stop : ℕ) (K_real θ : ℝ) (hK : 0 < K_real) (hθ0 : 0 < θ) (hθ2 : θ ≤ 2)
    (W : Finset ℕ) (hW_sub : W ⊆ availGates P K_real start stop) (hW_ne : W.Nonempty) :
    ∃ win : GateWindow P n,
      win.cut = stop - start ∧
      (∀ i < win.N, start + win.gate i ∈ W) ∧
      (∀ i < win.N, P.loss ⊤ (start + win.gate i) < ⌈128 * K_real⌉₊ + 1) ∧
      (∀ i < win.N, (P.loss ⊤ (start + win.gate i) : ℝ) ≤ 128 * K_real) ∧
      θ * (W.card : ℝ) / 8 ≤ (win.N : ℝ) ∧
      win.N ≤ W.card ∧
      ((∀ i < win.N, 2 * K_real - (P.loss ⊤ (start + win.gate i) : ℝ) ≤ θ * K_real) ∨
        isDeficient P W K_real θ) := by
  classical
  have hW_Ico : W ⊆ Ico start stop := hW_sub.trans (filter_subset _ _)
  let C := CostWindows.candidates W (fun i => (P.loss ⊤ i : ℝ)) K_real θ
  by_cases hdef : isDeficient P W K_real θ
  · -- Deficient fallback: use all of W
    let win := gateWinFromFinset P n start stop W hW_Ico hW_ne
    refine ⟨win, rfl, fun i hi => gateWinFromFinset_mem P n start stop W hW_Ico hW_ne hi, ?_, ?_, ?_, le_rfl, Or.inr hdef⟩
    · intro i hi
      have hmem := hW_sub (gateWinFromFinset_mem P n start stop W hW_Ico hW_ne hi)
      have hle : (P.loss ⊤ (start + win.gate i) : ℝ) ≤ 128 * K_real := (mem_filter.1 hmem).2
      have hceil : 128 * K_real ≤ (⌈128 * K_real⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : (P.loss ⊤ (start + win.gate i) : ℝ) < ((⌈128 * K_real⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hltR
    · intro i hi
      exact (mem_filter.1 (hW_sub (gateWinFromFinset_mem P n start stop W hW_Ico hW_ne hi))).2
    · change θ * (W.card : ℝ) / 8 ≤ (W.card : ℝ)
      nlinarith [Nat.cast_nonneg (α := ℝ) W.card]
  · -- Non-deficient: use C = CostWindows.candidates W (loss) K_real θ
    have hC_card : θ * (W.card : ℝ) / 8 ≤ (C.card : ℝ) := by
      unfold isDeficient at hdef
      exact not_lt.1 hdef
    have hC_ne : C.Nonempty := by
      rw [← card_pos]
      have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.2 (card_pos.2 hW_ne)
      have hpos : (0 : ℝ) < (C.card : ℝ) := lt_of_lt_of_le (by positivity) hC_card
      exact_mod_cast hpos
    have hC_sub_W : C ⊆ W := filter_subset _ _
    have hC_Ico : C ⊆ Ico start stop := hC_sub_W.trans hW_Ico
    let win := gateWinFromFinset P n start stop C hC_Ico hC_ne
    refine ⟨win, rfl, fun i hi => hC_sub_W (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi),
      ?_, ?_, hC_card, card_le_card hC_sub_W, Or.inl ?_⟩
    · intro i hi
      have hmem := hW_sub (hC_sub_W (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi))
      have hle : (P.loss ⊤ (start + win.gate i) : ℝ) ≤ 128 * K_real := (mem_filter.1 hmem).2
      have hceil : 128 * K_real ≤ (⌈128 * K_real⌉₊ : ℝ) := Nat.le_ceil _
      have hltR : (P.loss ⊤ (start + win.gate i) : ℝ) < ((⌈128 * K_real⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hltR
    · intro i hi
      exact (mem_filter.1 (hW_sub (hC_sub_W (gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi)))).2
    · intro i hi
      have hmemC := gateWinFromFinset_mem P n start stop C hC_Ico hC_ne hi
      have htgt : (P.loss ⊤ (start + win.gate i) : ℝ) / K_real ∈ CostWindows.target θ :=
        (mem_filter.1 hmemC).2
      have hlb : 2 - θ < (P.loss ⊤ (start + win.gate i) : ℝ) / K_real := htgt.1
      have hmul : (2 - θ) * K_real < (P.loss ⊤ (start + win.gate i) : ℝ) :=
        (lt_div_iff₀ hK).1 hlb
      linarith

/-- Chronological sub-interval slicing: given `A ⊆ Ico b_start b_end` and positive target counts
`sizes` with `sizes.sum ≤ A.card`, splits `[b_start, b_end)` into consecutive disjoint sub-intervals
`[a_k, b_k)` whose intersections with `A` have exact cardinalities `sizes[k]`. -/
theorem sliceInterval (A : Finset ℕ) (b_start b_end : ℕ) (hA : A ⊆ Ico b_start b_end)
    (sizes : List ℕ) (hpos : ∀ m ∈ sizes, 0 < m) (hsum : sizes.sum ≤ A.card) :
    ∃ (cuts : List (ℕ × ℕ)) (hlen : cuts.length = sizes.length),
      (∀ i (hi : i < cuts.length), b_start ≤ (cuts[i]).1 ∧ (cuts[i]).1 < (cuts[i]).2 ∧ (cuts[i]).2 ≤ b_end) ∧
      (∀ i (hi : i + 1 < cuts.length), (cuts[i]).2 ≤ (cuts[i + 1]).1) ∧
      (∀ i (hi : i < cuts.length),
        (A.filter (fun x => (cuts[i]).1 ≤ x ∧ x < (cuts[i]).2)).card = sizes[i]'(hlen ▸ hi)) := by
  induction sizes generalizing A b_start with
  | nil =>
    exact ⟨[], rfl, fun i hi => by simp at hi, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  | cons m rest ih =>
    simp only [List.sum_cons] at hsum
    have hm_pos : 0 < m := hpos m (List.mem_cons_self ..)
    have hm_le : m ≤ A.card := by omega
    have hidx : m - 1 < A.card := by omega
    let pivot : ℕ := A.orderEmbOfFin rfl ⟨m - 1, hidx⟩
    let cut : ℕ := pivot + 1
    have hpiv_mem : pivot ∈ A := A.orderEmbOfFin_mem rfl ⟨m - 1, hidx⟩
    have hpiv_Ico : b_start ≤ pivot ∧ pivot < b_end := mem_Ico.1 (hA hpiv_mem)
    have hcut_le : cut ≤ b_end := by omega
    have hstart_lt : b_start < cut := by omega
    let A_head := A.filter (fun x => b_start ≤ x ∧ x < cut)
    let A_tail := A.filter (fun x => cut ≤ x)
    have hhead_card : A_head.card = m := by
      have heq : A_head = (univ.filter (fun j : Fin A.card => j.val < m)).image (A.orderEmbOfFin rfl) := by
        ext x
        simp only [A_head, mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨hxA, _, hxlt⟩
          have hx_rng : x ∈ Set.range (A.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin A rfl]; exact hxA
          obtain ⟨j, rfl⟩ := hx_rng
          refine ⟨j, ?_, rfl⟩
          by_contra hge
          have hlt_fin : (⟨m - 1, hidx⟩ : Fin A.card) < j := by
            show m - 1 < j.val; omega
          have hpiv_lt : pivot < A.orderEmbOfFin rfl j := (A.orderEmbOfFin rfl).strictMono hlt_fin
          dsimp only [cut] at hxlt
          omega
        · rintro ⟨j, hj, rfl⟩
          have hmem := A.orderEmbOfFin_mem rfl j
          have hge_start : b_start ≤ A.orderEmbOfFin rfl j := (mem_Ico.1 (hA hmem)).1
          have hle_fin : j ≤ ⟨m - 1, hidx⟩ := by show j.val ≤ m - 1; omega
          have hle_piv : A.orderEmbOfFin rfl j ≤ pivot := (A.orderEmbOfFin rfl).monotone hle_fin
          exact ⟨hmem, hge_start, by omega⟩
      rw [heq, card_image_of_injective _ (A.orderEmbOfFin rfl).injective]
      have hfin : (univ.filter (fun j : Fin A.card => j.val < m)).card = m := by
        have himg : univ.filter (fun j : Fin A.card => j.val < m) =
            (range m).attach.image (fun j => ⟨j.val, lt_of_lt_of_le (mem_range.1 j.property) hm_le⟩) := by
          ext j
          simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, Subtype.exists, mem_range]
          constructor
          · intro hj; exact ⟨j.val, hj, rfl⟩
          · rintro ⟨k, hk, hkj⟩
            have : j.val = k := congrArg Fin.val hkj.symm
            omega
        rw [himg, card_image_of_injective]
        · rw [card_attach, card_range]
        · intro a b hab
          exact Subtype.ext (congrArg Fin.val hab)
      exact hfin
    have hsplit_card : A_head.card + A_tail.card = A.card := by
      have hdisj : Disjoint A_head A_tail := by
        rw [disjoint_left]
        intro x hx1 hx2
        have h1 := (mem_filter.1 hx1).2.2
        have h2 := (mem_filter.1 hx2).2
        omega
      have hunion : A_head ∪ A_tail = A := by
        ext x
        simp only [A_head, A_tail, mem_union, mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hx
          have hge : b_start ≤ x := (mem_Ico.1 (hA hx)).1
          by_cases hlt : x < cut
          · exact Or.inl ⟨hx, hge, hlt⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← card_union_of_disjoint hdisj, hunion]
    have htail_sub : A_tail ⊆ Ico cut b_end := by
      intro x hx
      obtain ⟨hxA, hxge⟩ := mem_filter.1 hx
      exact mem_Ico.2 ⟨hxge, (mem_Ico.1 (hA hxA)).2⟩
    have htail_sum : rest.sum ≤ A_tail.card := by omega
    obtain ⟨cuts_tail, hlen_t, hbounds_t, hmono_t, hcards_t⟩ :=
      ih A_tail cut htail_sub (fun r hr => hpos r (List.mem_cons_of_mem m hr)) htail_sum
    refine ⟨(b_start, cut) :: cuts_tail, by simp [hlen_t], ?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact ⟨le_rfl, hstart_lt, hcut_le⟩
      | succ j =>
        simp only [List.length_cons] at hi
        have hj : j < cuts_tail.length := by omega
        simp only [List.getElem_cons_succ]
        obtain ⟨h1, h2, h3⟩ := hbounds_t j hj
        exact ⟨by omega, h2, h3⟩
    · intro i hi
      cases i with
      | zero =>
        have h0 : 0 < cuts_tail.length := by
          simp only [List.length_cons] at hi; omega
        exact (hbounds_t 0 h0).1
      | succ j =>
        have hj : j + 1 < cuts_tail.length := by
          simp only [List.length_cons] at hi; omega
        exact hmono_t j hj
    · intro i hi
      cases i with
      | zero => exact hhead_card
      | succ j =>
        simp only [List.length_cons] at hi
        have hj : j < cuts_tail.length := by omega
        simp only [List.getElem_cons_succ]
        have heq_filt : A.filter (fun x => (cuts_tail[j]).1 ≤ x ∧ x < (cuts_tail[j]).2) =
            A_tail.filter (fun x => (cuts_tail[j]).1 ≤ x ∧ x < (cuts_tail[j]).2) := by
          ext x
          simp only [A_tail, mem_filter]
          have hge_cut : cut ≤ (cuts_tail[j]).1 := (hbounds_t j hj).1
          constructor
          · rintro ⟨hxA, h1, h2⟩; exact ⟨⟨hxA, by omega⟩, h1, h2⟩
          · rintro ⟨⟨hxA, _⟩, h1, h2⟩; exact ⟨hxA, h1, h2⟩
        rw [heq_filt]
        exact hcards_t j hj

/-- Finite support set of `p : Law` as a `Finset ℤ`. -/
def lawSupport (p : Law) : Finset ℤ := univ.image p.x

lemma lawSupport_card_le (p : Law) : (lawSupport p).card ≤ Fintype.card p.A :=
  card_image_le.trans (by rw [card_univ])

/-- Exact finite support `V` covering all pairwise sums of `p.combine q` and all cross sums
of `(p.combine q).combine ζ`, with `|V| ≤ (|A_p|*|A_q|)^2 + |A_p|*|A_q|*|A_ζ|`, completely
independent of the maximum degree `M`! -/
def pairMergeSupport (p q ζ : Law) : Finset ℤ :=
  let spq := lawSupport (p.combine q)
  let sζ := lawSupport ζ
  ((spq ×ˢ spq).image (fun ab => ab.1 + ab.2)) ∪
  ((spq ×ˢ sζ).image (fun ab => ab.1 + ab.2))

lemma pairMergeSupport_card_le (p q ζ : Law) :
    (pairMergeSupport p q ζ).card ≤
      (Fintype.card p.A * Fintype.card q.A) ^ 2 +
      Fintype.card p.A * Fintype.card q.A * Fintype.card ζ.A := by
  unfold pairMergeSupport
  have hspq : (lawSupport (p.combine q)).card ≤ Fintype.card p.A * Fintype.card q.A := by
    have h1 := lawSupport_card_le (p.combine q)
    change (lawSupport (p.combine q)).card ≤ Fintype.card (p.A × q.A) at h1
    rwa [Fintype.card_prod] at h1
  have hsζ : (lawSupport ζ).card ≤ Fintype.card ζ.A := lawSupport_card_le ζ
  have h1 : (((lawSupport (p.combine q) ×ˢ lawSupport (p.combine q)).image (fun ab => ab.1 + ab.2))).card ≤
      (Fintype.card p.A * Fintype.card q.A) ^ 2 := by
    refine card_image_le.trans ?_
    rw [card_product, sq]
    exact Nat.mul_le_mul hspq hspq
  have h2 : (((lawSupport (p.combine q) ×ˢ lawSupport ζ).image (fun ab => ab.1 + ab.2))).card ≤
      Fintype.card p.A * Fintype.card q.A * Fintype.card ζ.A := by
    refine card_image_le.trans ?_
    rw [card_product]
    exact Nat.mul_le_mul hspq hsζ
  exact (card_union_le _ _).trans (Nat.add_le_add h1 h2)

lemma pair_atom_zero_outside {p q ζ : Law} (r : RetainedLevel (p.combine q))
    (hsupp : ∀ i : Fin r.T, r.sample i ∈ lawSupport (p.combine q))
    {z : ℤ} (hz : z ∉ pairMergeSupport p q ζ) :
    OriginalOuter.atom (OriginalOuter.prodWeight (prefixWeight : Fin r.T → ℝ) prefixWeight)
      (fun ab => r.sample ab.1 + r.sample ab.2) z = 0 := by
  unfold OriginalOuter.atom
  apply sum_eq_zero
  intro ab _
  apply ite_eq_right
  intro heq
  exfalso
  apply hz
  unfold pairMergeSupport
  apply mem_union_left
  rw [mem_image]
  exact ⟨(r.sample ab.1, r.sample ab.2), mem_product.2 ⟨hsupp ab.1, hsupp ab.2⟩, heq⟩

lemma merge_atom_zero_outside {p q ζ : Law} (r : RetainedLevel (p.combine q))
    (hsupp : ∀ i : Fin r.T, r.sample i ∈ lawSupport (p.combine q))
    {z : ℤ} (hz : z ∉ pairMergeSupport p q ζ) :
    OriginalOuter.atom (r.out.combine ζ).w (r.out.combine ζ).x z = 0 := by
  unfold OriginalOuter.atom
  apply sum_eq_zero
  intro ab _
  apply ite_eq_right
  intro heq
  exfalso
  apply hz
  unfold pairMergeSupport
  apply mem_union_right
  rw [mem_image]
  exact ⟨(r.out.x ab.1, ζ.x ab.2), mem_product.2 ⟨hsupp ab.1.val, mem_image.2 ⟨ab.2, mem_univ _, rfl⟩⟩, heq⟩

end
end MultiplicationBudget.RollingFourier
