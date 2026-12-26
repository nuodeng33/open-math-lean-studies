module

public import RankCompetition.NR01.TransferGraph
public import Mathlib.NumberTheory.Real.GoldenRatio

/-! Weight Boolean intervals by a power of the inverse golden
ratio. Intervals for the two opposite orders then have product
one, regardless of the size of the corresponding active set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] {A P : V → Finset I} {B : Finset I}

lemma inverse_base : 1 + goldenRatio⁻¹ = goldenRatio := by
  apply mul_left_cancel₀ goldenRatio_pos.ne'
  rw [mul_add,mul_one,mul_inv_cancel₀ goldenRatio_pos.ne',← sq,goldenRatio_sq]

omit [DecidableEq I] in
lemma golden_total (B : Finset I) :
    ∑ s ∈ B.powerset, goldenRatio⁻¹ ^ s.card = goldenRatio ^ B.card := by
  have he := prod_one_add (f := fun _ : I => goldenRatio⁻¹) B
  simpa only [prod_const,inverse_base] using he.symm

def slots (a p : Finset I) := (a \ p).powerset.image fun s => p ∪ s

lemma slot_bounds {a p s : Finset I} (hp : p ⊆ a) (hs : s ∈ slots a p) :
    p ⊆ s ∧ s ⊆ a := by
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
  exact ⟨subset_union_left,union_subset hp ((mem_powerset.mp ht).trans sdiff_subset)⟩

lemma slot_weight (a p : Finset I) :
    ∑ s ∈ slots a p, goldenRatio⁻¹ ^ s.card =
      (goldenRatio⁻¹ ^ p.card) * goldenRatio ^ (a \ p).card := by
  have hd (s) (hs : s ∈ (a \ p).powerset) : Disjoint p s :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp (mem_powerset.mp hs hj)).2 hi)
  have hu : Set.InjOn (fun s => p ∪ s) ((a \ p).powerset : Set (Finset I)) := by
    intro s hs t ht he
    change p ∪ s = p ∪ t at he
    ext i
    by_cases hi : i ∈ p
    · exact iff_of_false (disjoint_left.mp (hd s hs) hi) (disjoint_left.mp (hd t ht) hi)
    simpa [hi] using (show i ∈ p ∪ s ↔ i ∈ p ∪ t by rw [he])
  rw [slots,sum_image hu,← golden_total,mul_sum]
  exact sum_congr rfl fun s hs => by rw [card_union_of_disjoint (hd s hs),pow_add]

variable [Fintype V]

lemma Identifies.golden (h : Identifies A P) (hp : ∀ x, P x ⊆ A x) (ha : ∀ x, A x ⊆ B) :
    ∑ x, (goldenRatio⁻¹ ^ (P x).card) * goldenRatio ^ (A x \ P x).card ≤
      goldenRatio ^ B.card := by
  let S := fun x => slots (A x) (P x)
  have hd : (↑(univ : Finset V) : Set V).PairwiseDisjoint S := by
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro s hs ht
    have h₁ := slot_bounds (hp x) hs
    have h₂ := slot_bounds (hp y) ht
    exact hne (h x y (h₁.1.trans h₂.2) (h₂.1.trans h₁.2))
  have hu : univ.biUnion S ⊆ B.powerset := by
    intro s hs
    obtain ⟨x,_,he⟩ := mem_biUnion.mp hs
    exact mem_powerset.mpr ((slot_bounds (hp x) he).2.trans (ha x))
  rw [← golden_total B]
  have he := sum_le_sum_of_subset_of_nonneg (f := fun s => goldenRatio⁻¹ ^ s.card)
    hu (fun _ _ _ => pow_nonneg (inv_pos.mpr goldenRatio_pos).le _)
  rw [sum_biUnion hd] at he
  simpa only [S,slot_weight] using he

lemma golden_pair (p q : ℕ) : 2 ≤
    (goldenRatio⁻¹ ^ p) * goldenRatio ^ q + (goldenRatio⁻¹ ^ q) * goldenRatio ^ p := by
  have hp := goldenRatio_pos
  rw [inv_pow,inv_pow]
  field_simp
  linarith only [sq_nonneg (goldenRatio^p - goldenRatio^q)]

theorem Reversible.golden (h : Reversible A) (ha : ∀ x, A x ⊆ B) :
    (Fintype.card V : ℝ) ≤ goldenRatio ^ B.card := by
  obtain ⟨P,hp,h₁,h₂⟩ := h
  have h₀ := h₁.golden hp ha
  have hr := h₂.golden (fun _ => sdiff_subset) ha
  have hc (x) : A x \ (A x \ P x) = P x := by
    ext i
    simp only [mem_sdiff]
    exact ⟨fun e => by_contra fun he => e.2 ⟨e.1,he⟩,fun e => ⟨hp x e,fun he => he.2 e⟩⟩
  simp_rw [hc] at hr
  have hh := sum_le_sum (s := univ) (fun x _ => golden_pair (P x).card (A x \ P x).card)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at hh
  linarith

omit [Fintype V] in
lemma Reversible.on_labels (h : Reversible A)
    (hf : ∀ x y i, i ∉ B → (i ∈ A x ↔ i ∈ A y)) :
    Reversible (fun x => A x ∩ B) := by
  obtain ⟨P,hp,h₁,h₂⟩ := h
  have ht {Q : V → Finset I} (hq : ∀ x, Q x ⊆ A x) (he : Identifies A Q) :
      Identifies (fun x => A x ∩ B) (fun x => Q x ∩ B) := by
    have hh (x y) (h : Q x ∩ B ⊆ A y ∩ B) : Q x ⊆ A y := by
      intro i hi
      by_cases hb : i ∈ B
      · exact (mem_inter.mp (h (mem_inter.mpr ⟨hi,hb⟩))).1
      exact (hf x y i hb).mp (hq x hi)
    exact fun x y hx hy => he x y (hh x y hx) (hh y x hy)
  refine ⟨fun x => P x ∩ B,fun x => inter_subset_inter (hp x) (Subset.refl _),ht hp h₁,?_⟩
  have eq (x) : (A x ∩ B) \ (P x ∩ B) = (A x \ P x) ∩ B := by
    ext i
    simp only [mem_sdiff,mem_inter]
    tauto
  simp_rw [eq]
  exact ht (fun _ => sdiff_subset) h₂

end RankCompetition.NR01.Transfer
