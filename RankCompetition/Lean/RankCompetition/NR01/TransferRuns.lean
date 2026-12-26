module

public import RankCompetition.NR01.TransferGolden

/-! Two nonalternating words coding the positions injectively.
For an adjacent change of a letter, the next letter is new or
the current letter has its last occurrence here. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Runs

variable {V α β : Type*} [LinearOrder V] [DecidableEq α] [DecidableEq β]
  {W : Finset V} {f : V → α} {g : V → β}

def Nonalternating (W : Finset V) (f : V → α) :=
  ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, ∀ d ∈ W,
    a < b → b < c → c < d → f a = f c → f b = f d → f a = f b

def starts (W : Finset V) (f : V → α) :=
  W.filter fun x => ∀ y ∈ W, y < x → f y ≠ f x

def ends (W : Finset V) (f : V → α) :=
  W.filter fun x => ∀ y ∈ W, x < y → f y ≠ f x

def Following (W : Finset V) (x y : V) :=
  x ∈ W ∧ y ∈ W ∧ x < y ∧ ∀ z ∈ W, x < z → y ≤ z

lemma start_bound (W : Finset V) (f : V → α) :
    (starts W f).card ≤ (W.image f).card := by
  have hi : Set.InjOn f (starts W f) := by
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    exact le_antisymm (le_of_not_gt fun h => h₁ y hy h he.symm)
      (le_of_not_gt fun h => h₂ x hx h he)
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_mono f (filter_subset _ _))

lemma end_bound (W : Finset V) (f : V → α) :
    (ends W f).card ≤ (W.image f).card := by
  have hi : Set.InjOn f (ends W f) := by
    intro x hx y hy he
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    exact le_antisymm (le_of_not_gt fun h => h₂ x hx h he)
      (le_of_not_gt fun h => h₁ y hy h he.symm)
  rw [← card_image_of_injOn hi]
  exact card_le_card (image_mono f (filter_subset _ _))

lemma Nonalternating.step (h : Nonalternating W f) {x y} (he : Following W x y)
    (hne : f x ≠ f y) (hs : y ∉ starts W f) : x ∈ ends W f := by
  have hh : ∃ z ∈ W, z < y ∧ f z = f y := by
    by_contra! hc
    exact hs (mem_filter.mpr ⟨he.2.1,hc⟩)
  obtain ⟨z,hz,hzy,hf⟩ := hh
  have hzx : z < x := by
    rcases lt_trichotomy z x with hl|rfl|hg
    · exact hl
    · contradiction
    exact (hzy.not_ge (he.2.2.2 z hz hg)).elim
  apply mem_filter.mpr
  refine ⟨he.1,?_⟩
  intro a ha hxa hfa
  have hya : y < a := (he.2.2.2 a ha hxa).lt_of_ne
    (fun h => hne (hfa.symm.trans (congrArg _ h.symm)))
  have heq := h z hz x he.1 y he.2.1 a ha hzx he.2.2.1 hya hf hfa.symm
  exact hne (heq.symm.trans hf)

lemma previous {y : V} (hy : y ∈ W) (hs : y ∉ starts W f) :
    ∃ x, Following W x y := by
  let D := W.filter fun x => x < y
  have hd : D.Nonempty := by
    by_contra h
    exact hs (mem_filter.mpr ⟨hy,fun z hz hzy _ => h ⟨z,mem_filter.mpr ⟨hz,hzy⟩⟩⟩)
  obtain ⟨x,hx,hm⟩ := D.exists_max_image id hd
  obtain ⟨hx,hxy⟩ := mem_filter.mp hx
  refine ⟨x,hx,hy,hxy,?_⟩
  intro z hz hxz
  exact le_of_not_gt fun h => hxz.not_ge (hm z (mem_filter.mpr ⟨hz,h⟩))

theorem bound (hf : Nonalternating W f) (hg : Nonalternating W g)
    (hi : ∀ x ∈ W, ∀ y ∈ W, f x = f y → g x = g y → x = y) :
    W.card ≤ 2 * (W.image f).card + 2 * (W.image g).card := by
  let A := starts W f ∪ starts W g
  let B := ends W f ∪ ends W g
  let D := W \ A
  have he (y : D) : ∃ x : B, Following W x.val y.val := by
    obtain ⟨hy,hny⟩ := mem_sdiff.mp y.property
    have h₁ : y.val ∉ starts W f := fun h => hny (mem_union_left _ h)
    have h₂ : y.val ∉ starts W g := fun h => hny (mem_union_right _ h)
    obtain ⟨x,hx⟩ := previous hy h₁
    have hb : x ∈ B := by
      by_cases h : f x = f y.val
      · exact mem_union_right _ (hg.step hx
          (fun hh => hx.2.2.1.ne (hi x hx.1 y.val hy h hh)) h₂)
      exact mem_union_left _ (hf.step hx h h₁)
    exact ⟨⟨x,hb⟩,hx⟩
  choose p hp using he
  have hinj : Function.Injective p := by
    intro x y h
    have h₁ := hp x
    have h₂ := hp y
    rw [h] at h₁
    exact Subtype.ext (le_antisymm (h₁.2.2.2 _ h₂.2.1 h₂.2.2.1) (h₂.2.2.2 _ h₁.2.1 h₁.2.2.1))
  have hc : D.card ≤ B.card := by simpa using Fintype.card_le_of_injective p hinj
  have hA : A.card ≤ (W.image f).card + (W.image g).card :=
    (card_union_le _ _).trans (Nat.add_le_add (start_bound _ _) (start_bound _ _))
  have hB : B.card ≤ (W.image f).card + (W.image g).card :=
    (card_union_le _ _).trans (Nat.add_le_add (end_bound _ _) (end_bound _ _))
  have hu : A ⊆ W := union_subset (filter_subset _ _) (filter_subset _ _)
  have hh : D.card + A.card = W.card := card_sdiff_add_card_eq_card hu
  omega

end RankCompetition.NR01.Transfer.Runs
