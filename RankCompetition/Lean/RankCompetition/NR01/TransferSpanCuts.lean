module

public import RankCompetition.NR01.TransferNonfaces

/-! A rank argument using the nonzero coordinates. A disjoint pair
splits a finite family between two proper subspaces. A disjoint triple
saves a further quarter by splitting across codimension two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts

variable {I V : Type*} [Fintype I] (F : V → I → ℝ)

def hull (W : Finset V) := Submodule.span ℝ (F '' (W : Set V))

def dim (W : Finset V) := finrank ℝ (hull F W)

def live (W : Finset V) (i : I) := ∃ x ∈ W, F x i ≠ 0

def separate (W : Finset V) (i j : I) := ∀ x ∈ W, F x i = 0 ∨ F x j = 0

def emptyAt (W : Finset V) (i : I) := W.filter fun x => F x i = 0

def splittable (W : Finset V) := ∀ U ⊆ W, 1 < U.card →
  ∃ i j, live F U i ∧ live F U j ∧ separate F U i j

def triple (W : Finset V) := ∃ i j k, live F W i ∧ live F W j ∧ live F W k ∧
    separate F W i j ∧ separate F W i k ∧ separate F W j k

variable {F} {W U : Finset V} {i j : I}

omit [Fintype I] in
lemma mem_hull {x : V} (hx : x ∈ W) : F x ∈ hull F W := Submodule.subset_span ⟨x,hx,rfl⟩

lemma dim_pos (h : ∀ x ∈ W, F x ≠ 0) (hw : W.Nonempty) : 0 < dim F W := by
  obtain ⟨x,hx⟩ := hw
  have he : (⊥ : Submodule ℝ (I → ℝ)) < hull F W :=
    lt_of_le_not_ge bot_le (fun hh => h x hx (hh (mem_hull hx)))
  simpa [dim] using Submodule.finrank_lt_finrank_of_lt he

lemma live.less (h : live F W i) : dim F (emptyAt F W i) < dim F W := by
  obtain ⟨x,hx,hi⟩ := h
  apply Submodule.finrank_lt_finrank_of_lt
  have hu : hull F (emptyAt F W i) ≤ LinearMap.ker (LinearMap.proj i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    exact (mem_filter.mp hy).2
  exact lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (fun _ hz => (mem_filter.mp hz).1)))
    (fun hh => hi (hu (hh (mem_hull hx))))

omit [Fintype I] in
lemma separate.swap (h : separate F W i j) : separate F W j i := fun x hx => (h x hx).symm

omit [Fintype I] in
lemma separate.survives (h : separate F W i j) (hj : live F W j) :
    live F (emptyAt F W i) j := by
  obtain ⟨x,hx,hj⟩ := hj
  exact ⟨x,mem_filter.mpr ⟨hx,(h x hx).resolve_right hj⟩,hj⟩

omit [Fintype I] in
lemma splittable.sub (h : splittable F W) (hu : U ⊆ W) : splittable F U :=
  fun _ hv => h _ (hv.trans hu)

theorem binary (h : splittable F W) (hn : ∀ x ∈ W, F x ≠ 0) :
    2 * W.card ≤ 2 ^ dim F W := by
  suffices he : ∀ d, ∀ U ⊆ W, dim F U ≤ d → 2 * U.card ≤ 2^d from he _ W (Subset.refl _) le_rfl
  intro d
  induction d with
  | zero =>
    intro U hu hd
    have hz : U = ∅ := by
      by_contra e
      exact (dim_pos (fun x hx => hn x (hu hx)) (ne_empty_iff_nonempty.mp e)).not_ge hd
    simp [hz]
  | succ d ih =>
    intro U hu hd
    by_cases hl : U.card ≤ 1
    · exact (Nat.mul_le_mul_left 2 hl).trans (by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ d+1 by omega))
    obtain ⟨i,j,hi,hj,he⟩ := h U hu (by omega)
    have hsub : U ⊆ emptyAt F U i ∪ emptyAt F U j := by
      intro x hx
      rcases he x hx with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := ih (emptyAt F U i) ((filter_subset _ _).trans hu) (by have := hi.less;omega)
    have h₂ := ih (emptyAt F U j) ((filter_subset _ _).trans hu) (by have := hj.less;omega)
    rw [pow_succ]
    omega

theorem ternary (h : splittable F W) (hn : ∀ x ∈ W, F x ≠ 0) (ht : triple F W) :
    8 * W.card ≤ 3 * 2 ^ dim F W := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := ht
  let A := fun a b => emptyAt F (emptyAt F W a) b
  have bound (a b) (ha : live F W a) (hb : live F W b) (he : separate F W a b) :
      8 * (A a b).card ≤ 2 ^ dim F W := by
    have hu : A a b ⊆ W := (filter_subset _ _).trans (filter_subset _ _)
    have hc := binary (h.sub hu) (fun x hx => hn x (hu hx))
    have hd : dim F (A a b) + 2 ≤ dim F W := by
      unfold A
      have := ha.less
      have := (he.survives hb).less
      omega
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    rw [pow_add] at hp
    omega
  have hsub : W ⊆ A i j ∪ A i k ∪ A j k := by
    intro x hx
    simp only [A,emptyAt,mem_union,mem_filter]
    have := hij x hx
    have := hik x hx
    have := hjk x hx
    tauto
  have hc := Conflicts.cover_three hsub
  have h₁ := bound i j hi hj hij
  have h₂ := bound i k hi hk hik
  have h₃ := bound j k hj hk hjk
  omega

end RankCompetition.NR01.Transfer.SpanCuts
