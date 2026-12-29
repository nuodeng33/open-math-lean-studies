module

public import LogRank.VolumeMain
public import LogRank.MarginProtocol
public import LogRank.ProfileSize

/-! Only the projections of fully observed columns on short lists of actual rows are counted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

variable {E : Matrix X Y ℝ}

def clear (E : Matrix X Y ℝ) (l : Fin m ↪ X) (y : Y) : Prop :=
  ∀ i, E (l i) y = 0

def word (f : X → Y → Bool) (l : Fin m ↪ X) (y : Y) : Finset (Fin m) :=
  univ.filter fun i => f (l i) y = true

@[simp] theorem mem_word {l : Fin m ↪ X} {i : Fin m} {y : Y} :
    i ∈ word f l y ↔ f (l i) y = true := by simp [word]

variable [Fintype Y]

def patterns (f : X → Y → Bool) (E : Matrix X Y ℝ) (l : Fin m ↪ X) :=
  (univ.filter (clear E l)).image (word f l)

theorem mem_patterns {l : Fin m ↪ X} {p : Finset (Fin m)} :
    p ∈ patterns f E l ↔ ∃ y, clear E l y ∧ word f l y = p := by simp [patterns]

def Few (f : X → Y → Bool) (E : Matrix X Y ℝ) (r z : ℕ) : Prop :=
  ∀ {m : ℕ}, m ≤ r → ∀ l : Fin m ↪ X, (patterns f E l).card ≤ 2^z

theorem Few.classify (hp : Few f E r z) {A : Finset X} {B : Finset Y}
    (hr : (bitMatrix (strip f A)).rank ≤ r)
    (he : ∀ i ∈ A, ∀ j ∈ B, E i j = 0) :
    ∃ V ⊆ B, B.card ≤ 2^z*V.card ∧
      ∀ i ∈ A, ∀ y ∈ V, ∀ y' ∈ V, f i y = f i y' := by
  have hm := (swap_rank (strip f A)).trans_le hr
  obtain ⟨l,hl⟩ := row_separator (Function.swap (strip f A))
  let e := l.trans (Function.Embedding.subtype (fun x => x ∈ A))
  have hs : B.image (word f e) ⊆ patterns f E e := by
    intro p h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_patterns.mpr ⟨y,fun i => he _ (l i).property _ hy,rfl⟩
  have ht : (B.image (word f e)).card ≤ 2^z := (card_le_card hs).trans (hp hm e)
  by_cases hB : B.Nonempty
  case neg => exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp hB],by simp⟩
  have hn : Nonempty ↥(B.image (word f e)) := (hB.image _).to_subtype
  let w (y : ↥B) : ↥(B.image (word f e)) := ⟨word f e y,mem_image_of_mem _ y.property⟩
  obtain ⟨u,hu⟩ := Sparse.large_class univ w
  rw [card_univ,Fintype.card_coe,Fintype.card_coe] at hu
  let W := univ.filter fun y => w y = u
  refine ⟨ambient W,Sparse.ambient_subset W,?_,?_⟩
  · rw [stable_ambient_card]
    exact hu.trans (Nat.mul_le_mul_right _ ht)
  intro i hi y hy y' hy'
  obtain ⟨a,ha,rfl⟩ := mem_ambient.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_ambient.mp hy'
  have hw : word f e a = word f e b :=
    congrArg Subtype.val ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  apply congrFun ((hl a b).mpr ?_) (⟨i,hi⟩ : ↥A)
  intro j
  change f (e j) a = f (e j) b
  apply Bool.eq_iff_iff.mpr
  rw [← mem_word,← mem_word,hw]

end LogRank.Erasure
