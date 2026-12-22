module

public import StructureCompetition.MatrixPolynomial.MaximalOutputs
public import StructureCompetition.CubicMenus.Flat
public import StructureCompetition.CubicMenus.Folds

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- MATRIX-POLYNOMIAL (3). The parameter p is the number of right
letters, so the first n-p ordered eigenvalues are capped above. -/
def cut (b : ℝ) (p : Fin (n+1)) : Set (HermitianMat 𝕜 n) :=
  {Y | CutFits n (hiSlots b Y.sortedEig).card (loSlots b Y.sortedEig).card p}

/-- The lower/upper multiplicities can also be read slot by slot. -/
lemma mem_cut_iff (p : Fin (n+1)) (Y : HermitianMat 𝕜 n) :
    Y ∈ cut b p ↔ ∀ i : Fin n, (i.val < n-p.val → Y.sortedEig i ≤ b) ∧
      (n-p.val ≤ i.val → -b ≤ Y.sortedEig i) := by
  have hp := Nat.le_of_lt_succ p.isLt
  have hm := Y.sortedEig_monotone
  constructor
  · rintro ⟨h₁,h₂⟩ i
    constructor
    · intro hi
      by_contra! hz
      have hsub : Finset.Ici i ⊆ hiSlots b Y.sortedEig :=
        fun k hk => mem_hiSlots.mpr (hz.trans_le (hm (Finset.mem_Ici.mp hk)))
      have hc := (Finset.card_le_card hsub).trans h₁
      rw [Fin.card_Ici] at hc
      omega
    · intro hi
      by_contra! hz
      have hsub : Finset.Iic i ⊆ loSlots b Y.sortedEig :=
        fun k hk => mem_loSlots.mpr ((hm (Finset.mem_Iic.mp hk)).trans_lt hz)
      have hc := (Finset.card_le_card hsub).trans h₂
      rw [Fin.card_Iic] at hc
      omega
  · intro h
    constructor
    · refine (Finset.card_le_card ?_).trans (card_right hp).le
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,le_of_not_gt
        (fun hlt => (mem_hiSlots.mp hk).not_ge ((h k).1 hlt))⟩
    · refine (Finset.card_le_card ?_).trans (card_left (Nat.sub_le n p.val)).le
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge
        (fun hle => (mem_loSlots.mp hk).not_ge ((h k).2 hle))⟩

noncomputable def cutWord (ha : 0 < a) (p : Fin (n+1)) (i : Fin n) :
    Fin ((cubicPoly a).numExtr + 1) :=
  if i.val < n-p.val then 0 else ⟨2,by rw [cubic_extrema ha]; decide⟩

theorem cutWord_box (ha : 0 < a) (p : Fin (n+1)) :
    wordBox (𝕜 := 𝕜) (cubicPoly a) (cutWord ha p) = cut (2*a^3) p := by
  ext Y
  rw [mem_cut_iff]
  change (∀ i, Y.sortedEig i ∈ ((cubicPoly a).closedRange (cutWord ha p i)).toSet) ↔ _
  apply forall_congr'
  intro i
  rw [mem_cubic_range ha]
  by_cases hi : i.val < n-p.val
  · simp [cutWord,hi,hi.not_ge]
  · simp [cutWord,hi,le_of_not_gt hi]

/-- A concrete component for every cut, with the indicated word. -/
theorem component_of_cut (ha : 0 < a) (p : Fin (n+1)) :
    ∃ c : ConnectedComponents (robustLocus
      (matPoly (𝕜 := 𝕜) (n := n) (cubicPoly a))),
      componentWord (cubicPoly a) c = cutWord ha p ∧
      closure (compOutputs (cubicPoly a) c) = cut (2*a^3) p := by
  obtain ⟨c,hc⟩ := (componentWord_bijective (𝕜 := 𝕜) (n := n) (cubicPoly a)).2
    ⟨cutWord ha p,cubic_all_words ha _⟩
  have hw : componentWord (cubicPoly a) c = cutWord ha p := congrArg Subtype.val hc
  exact ⟨c,hw,by rw [closure_compOutputs_eq_wordBox,hw,cutWord_box]⟩

/-- Domination is uniform over the entire component closure. -/
theorem cut_of_component (ha : 0 < a)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) (cubicPoly a)))) :
    ∃ p : Fin (n+1), closure (compOutputs (cubicPoly a) c) ⊆ cut (2*a^3) p := by
  rw [closure_compOutputs_eq_wordBox]
  let w := componentWord (cubicPoly a) c
  let S := Finset.univ.filter fun i : Fin n => (w i).val = 2
  have hS := (Finset.card_le_univ S).trans (Fintype.card_fin n).le
  refine ⟨⟨S.card,Nat.lt_succ_of_le hS⟩,?_⟩
  intro Y hY
  have he (i : Fin n) := (mem_cubic_range ha (w i) (Y.sortedEig i)).mp (hY i)
  constructor
  · apply Finset.card_le_card (t := S)
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact of_not_not fun h => (mem_hiSlots.mp hi).not_ge ((he i).1 h)
  · have hsub : loSlots (2*a^3) Y.sortedEig ⊆ Sᶜ := by
      intro i hi
      apply Finset.mem_compl.mpr
      intro h
      have heq := (Finset.mem_filter.mp h).2
      exact (mem_loSlots.mp hi).not_ge ((he i).2 (by omega))
    simpa only [Finset.card_compl,Fintype.card_fin] using Finset.card_le_card hsub

/-- A flat spectrum beyond both thresholds belongs to exactly one cut. -/
theorem flat_private (𝕜 : Type*) [RCLike 𝕜] (p q : Fin (n+1))
    (hb : 0 ≤ b) {u : ℝ} (hu : b < u) :
    HermitianMat.diag (𝕜 := 𝕜) (flat n p.val (n-p.val) u u) ∈ cut b q ↔ p = q := by
  have h := hb.trans hu.le
  have hsum : p.val + (n-p.val) ≤ n := by omega
  have he := flat_outliers hsum hb hu hu
  simp only [cut,Set.mem_ofPred_eq,CutFits,HermitianMat.sortedEig_diag (flat_mono h h),
    he.1,he.2,Fin.ext_iff]
  omega

theorem cut_subset_iff (𝕜 : Type*) [RCLike 𝕜] (hb : 0 ≤ b) (p q : Fin (n+1)) :
    cut (𝕜 := 𝕜) b p ⊆ cut b q ↔ p = q := by
  have h := show b < b+1 by linarith
  exact ⟨fun hs => (flat_private 𝕜 p q hb h).mp (hs ((flat_private 𝕜 p p hb h).mpr rfl)),
    by rintro rfl; exact Set.Subset.rfl⟩

theorem cubic_maximal_closed_outputs (𝕜 : Type*) [RCLike 𝕜] (ha : 0 < a) (n : ℕ) :
    (cubicPoly a).maximalClosedOutputs 𝕜 n =
      Set.range (cut (𝕜 := 𝕜) (n := n) (2*a^3)) := by
  ext B
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := h.1
    obtain ⟨p,hp⟩ := cut_of_component ha c
    obtain ⟨d,_,hd⟩ := component_of_cut (𝕜 := 𝕜) ha p
    exact ⟨p,Set.Subset.antisymm (h.2 ⟨d,hd⟩ hp) hp⟩
  · rintro ⟨p,rfl⟩
    obtain ⟨c,_,hc⟩ := component_of_cut (𝕜 := 𝕜) ha p
    refine ⟨⟨c,hc⟩,?_⟩
    rintro _ ⟨d,rfl⟩ hsub
    obtain ⟨q,hq⟩ := cut_of_component ha d
    have he := (cut_subset_iff 𝕜 (show 0 ≤ 2*a^3 by positivity) p q).mp
      (Set.Subset.trans hsub hq)
    exact he.symm ▸ hq

theorem cubic_maximal_count (𝕜 : Type*) [RCLike 𝕜] (ha : 0 < a) (n : ℕ) :
    ((cubicPoly a).maximalClosedOutputs 𝕜 n).ncard = n+1 := by
  have hi : Function.Injective (cut (𝕜 := 𝕜) (n := n) (2*a^3)) :=
    fun p q h => (cut_subset_iff 𝕜 (by positivity) p q).mp h.subset
  rw [cubic_maximal_closed_outputs 𝕜 ha,Set.ncard_range_of_injective hi,Nat.card_fin]

end StructureCompetition.CubicMenus
