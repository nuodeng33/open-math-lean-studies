module

public import RankCompetition.NR01.TransferCubePack

/-! A largest family of distinct unordered cuts represents
all live labels, up to reversing their two sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts.Cube

variable {I V K : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  {F : V → I → ℝ} {W : Finset V}
  {a b : K → I} {S : Finset K} {x y : K}

def Same (F : V → I → ℝ) (W : Finset V) (a b : K → I) (x y : K) :=
  hit F W (a x) = hit F W (a y) ∧ hit F W (b x) = hit F W (b y)

def Reversed (F : V → I → ℝ) (W : Finset V) (a b : K → I) (x y : K) :=
  hit F W (a x) = hit F W (b y) ∧ hit F W (b x) = hit F W (a y)

def Covers (F : V → I → ℝ) (W : Finset V) (a b : K → I) (S : Finset K) :=
  ∀ x, Edge F W (a x) (b x) → ∃ y ∈ S, Same F W a b x y ∨ Reversed F W a b x y

omit [Fintype I] [Fintype K] [DecidableEq K] in
lemma Different.swap (h : Different F W a b x y) : Different F W a b y x :=
  fun _ hi _ hj => (h _ hj _ hi).symm

omit [Fintype K] [DecidableEq K] in
lemma Large.compare (h : Large F W) (ex : Edge F W (a x) (b x))
    (ey : Edge F W (a y) (b y)) (hne : ¬Different F W a b x y) :
    Same F W a b x y ∨ Reversed F W a b x y := by
  unfold Different at hne
  push Not at hne
  obtain ⟨i,hi,j,hj,he⟩ := hne
  simp only [sides,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact .inl ⟨he,h.opposite ex ey he⟩
  · exact .inr ⟨he,h.opposite ex ey.swap he⟩
  · exact .inr ⟨h.opposite ex.swap ey he,he⟩
  exact .inl ⟨h.opposite ex.swap ey.swap he,he⟩

omit [Fintype I] [Fintype K] in
lemma Pack.insert (p : Pack F W a b S) (ex : Edge F W (a x) (b x))
    (hd : ∀ y ∈ S, Different F W a b x y) : Pack F W a b (insert x S) := by
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ex
    exact p.edge y hy
  intro i hi j hj hne
  obtain hi'|hi' := mem_insert.mp hi
  · subst i
    exact hd j ((mem_insert.mp hj).resolve_left (Ne.symm hne))
  obtain hj'|hj' := mem_insert.mp hj
  · subst j
    exact (hd i hi').swap
  exact p.diff i hi' j hj' hne

theorem Large.maximal (h : Large F W) (a b : K → I) :
    ∃ S, Pack F W a b S ∧ Covers F W a b S := by
  let D := univ.filter (Pack F W a b)
  have he : D.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_univ _,⟨by simp,by simp⟩⟩⟩
  obtain ⟨S,hs,hm⟩ := D.exists_max_image card he
  have p := (mem_filter.mp hs).2
  refine ⟨S,p,?_⟩
  intro x ex
  by_cases hx : x ∈ S
  · exact ⟨x,hx,Or.inl ⟨rfl,rfl⟩⟩
  by_contra! hc
  have hd : ∀ y ∈ S, Different F W a b x y := by
    intro y hy
    by_contra hxy
    exact (h.compare ex (p.edge y hy) hxy).elim (hc y hy).1 (hc y hy).2
  have hu := hm (insert x S) (mem_filter.mpr ⟨mem_univ _,p.insert ex hd⟩)
  rw [card_insert_of_notMem hx] at hu
  omega

end RankCompetition.NR01.Transfer.SpanCuts.Cube
