module

public import RankCompetition.NR01.Model

/-! Two orderings of an arbitrary selected set of visible points give
two disjoint families of Boolean intervals. One may vary only a chosen
set of labels, retaining all other entries of each mask. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {V I : Type*} [DecidableEq I] [Fintype V] {A P : V → Finset I}

def Identifies (A P : V → Finset I) :=
  ∀ x y, P x ⊆ A y → P y ⊆ A x → x = y

def Reversible (A : V → Finset I) :=
  ∃ P : V → Finset I, (∀ x, P x ⊆ A x) ∧ Identifies A P ∧
    Identifies A (fun x => A x \ P x)

/-- Masks obtained by erasing any selected coordinates. -/
def erasures (a t : Finset I) :=
  (a ∩ t).powerset.image fun s => a \ s

def codes (A : V → Finset I) (t : Finset I) := univ.biUnion fun x => erasures (A x) t

lemma mem_erasures {a t s : Finset I} :
    s ∈ erasures a t ↔ a \ t ⊆ s ∧ s ⊆ a := by
  constructor
  · intro hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    exact ⟨sdiff_subset_sdiff (Subset.refl _) ((mem_powerset.mp hu).trans inter_subset_right),
      sdiff_subset⟩
  rintro ⟨hl,hr⟩
  refine mem_image.mpr ⟨a \ s,mem_powerset.mpr ?_,?_⟩
  · intro i hi
    have h := mem_sdiff.mp hi
    exact mem_inter.mpr ⟨h.1,by_contra fun hn => h.2 (hl (mem_sdiff.mpr ⟨h.1,hn⟩))⟩
  ext i
  simp only [mem_sdiff]
  exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1,hn⟩,
    fun h => ⟨hr h,fun hn => hn.2 h⟩⟩

lemma erasures_card (a t : Finset I) : (erasures a t).card = 2^(a ∩ t).card := by
  unfold erasures
  rw [card_image_of_injOn, card_powerset]
  intro s hs u hu he
  change a \ s = a \ u at he
  have hl : s ⊆ a := (mem_powerset.mp hs).trans inter_subset_left
  have hr : u ⊆ a := (mem_powerset.mp hu).trans inter_subset_left
  ext i
  constructor
  · intro hi
    by_contra hn
    exact (mem_sdiff.mp (he.symm ▸ mem_sdiff.mpr ⟨hl hi,hn⟩ : i ∈ a \ s)).2 hi
  intro hi
  by_contra hn
  exact (mem_sdiff.mp (he ▸ mem_sdiff.mpr ⟨hr hi,hn⟩ : i ∈ a \ u)).2 hi

lemma Identifies.count (h : Identifies A P) (t : Finset I) (hs : ∀ x, P x ⊆ A x) :
    ∑ x, 2^((A x \ P x) ∩ t).card ≤ (codes A t).card := by
  let C := fun x => erasures (A x) (t \ P x)
  have hc (x : V) : (C x).card = 2 ^ ((A x \ P x) ∩ t).card := by
    unfold C
    rw [erasures_card]
    congr 2
    ext i
    simp only [mem_inter,mem_sdiff]
    tauto
  have hp (x) (s : Finset I) (h₁ : s ∈ C x) : P x ⊆ s := by
    intro i hi
    exact (mem_erasures.mp h₁).1 (mem_sdiff.mpr ⟨hs x hi,
      fun he => (mem_sdiff.mp he).2 hi⟩)
  have hd : (↑(univ : Finset V) : Set V).PairwiseDisjoint C := by
    intro x _ y _ ne
    apply disjoint_left.mpr
    intro s h₁ h₂
    exact ne (h x y ((hp x s h₁).trans (mem_erasures.mp h₂).2)
      ((hp y s h₂).trans (mem_erasures.mp h₁).2))
  have hsub : univ.biUnion C ⊆ codes A t := by
    intro s h₀
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp h₀
    obtain ⟨hl,hr⟩ := mem_erasures.mp he
    exact mem_biUnion.mpr ⟨x,hx,mem_erasures.mpr
      ⟨(sdiff_subset_sdiff (Subset.refl _) sdiff_subset).trans hl,hr⟩⟩
  have h₀ := card_le_card hsub
  rwa [card_biUnion hd,sum_congr rfl (fun x _ => hc x)] at h₀

/-- Weighted capacity inequality for the visible masks. -/
theorem Reversible.weighted (h : Reversible A) (t : Finset I) :
    ∑ x, √((2:ℝ)^(A x ∩ t).card) ≤ (codes A t).card := by
  obtain ⟨P,hs,h₁,h₂⟩ := h
  let Q := fun x => A x \ P x
  have hq (x) : Q x ⊆ A x := sdiff_subset
  have he (x) : A x \ Q x = P x := by
    ext i
    simp only [Q,mem_sdiff]
    exact ⟨fun h => by_contra fun hn => h.2 ⟨h.1,hn⟩,
      fun h => ⟨hs x h,fun hn => hn.2 h⟩⟩
  have hp : ∑ x, (2:ℝ)^(P x ∩ t).card ≤ (codes A t).card := by
    have H := Identifies.count (P := Q) h₂ t hq
    simp_rw [he] at H
    exact_mod_cast H
  have hj : ∑ x, (2:ℝ)^(Q x ∩ t).card ≤ (codes A t).card := by
    exact_mod_cast h₁.count t hs
  have hb (x) : 2*√((2:ℝ)^(A x ∩ t).card) ≤
      (2:ℝ)^(P x ∩ t).card + 2^(Q x ∩ t).card := by
    have eq : Q x ∩ t = (A x ∩ t) \ (P x ∩ t) := by
      ext i
      simp only [Q,mem_inter,mem_sdiff]
      tauto
    have sub := inter_subset_inter (hs x) (Subset.refl t)
    have hr : (A x ∩ t).card = (P x ∩ t).card + (Q x ∩ t).card := by
      rw [eq,card_sdiff_of_subset sub, Nat.add_sub_of_le (card_le_card sub)]
    rw [hr,pow_add,Real.sqrt_mul (by positivity)]
    nlinarith only [sq_nonneg (√((2:ℝ)^(P x ∩ t).card) - √((2:ℝ)^(Q x ∩ t).card)),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^(P x ∩ t).card),
      Real.sq_sqrt (by positivity : (0:ℝ) ≤ 2^(Q x ∩ t).card)]
  have hg := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [← mul_sum,sum_add_distrib] at hg
  linarith

theorem Reversible.uniform (h : Reversible A) (t : Finset I) {d : ℕ}
    (hd : ∀ x, (A x ∩ t).card = d) :
    Fintype.card V ^ 2 * 2^d ≤ (codes A t).card ^ 2 := by
  have he := h.weighted t
  simp only [hd, sum_const,card_univ,nsmul_eq_mul] at he
  have hq := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hq
  exact_mod_cast hq

end RankCompetition.NR01.Transfer
