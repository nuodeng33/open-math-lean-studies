module

public import TensorFrontiers.TR10.Cubic.Normalize.Dual

/-! Opposite neighbors preserve the other three vertices and the selected edge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type} [Fintype α] [DecidableEq α]
    {V : Submodule ℂ (α → ℂ)} {p : κ → α → ℂ}
    {i j k : α} {f g : κ}

omit [Fintype κ] [DecidableEq κ] in
theorem Panel.outside (ht : Tetra p V) (h : Panel p f g)
    (hi : p f i ≠ 0) (hj : p g i = 0) :
    supp (p f) ∩ supp (p g) = (supp (p f)).erase i := by
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨hf,hg⟩ := Finset.mem_inter.mp ha
    refine mem_erase.mpr ⟨?_, hf⟩
    rintro rfl
    exact in_supp.mp hg hj
  unfold Panel at h
  rw [h, card_erase_of_mem (in_supp.mpr hi), ht.four]

omit [Fintype κ] [DecidableEq κ] in
theorem Panel.keep (ht : Tetra p V) (h : Panel p f g)
    (hi : p f i ≠ 0) (hj : p g i = 0)
    (hne : j ≠ i) (hfj : p f j ≠ 0) : p g j ≠ 0 := by
  have hmem : j ∈ (supp (p f)).erase i := mem_erase.mpr ⟨hne,in_supp.mpr hfj⟩
  rw [← Panel.outside ht h hi hj] at hmem
  exact in_supp.mp (Finset.mem_inter.mp hmem).2

omit [Fintype κ] [DecidableEq κ] in
theorem Panel.difference (ht : Tetra p V) (h : Panel p f g) :
    (supp (p g) \ supp (p f)).card ≤ 1 := by
  have hh := Finset.card_sdiff_add_card_inter (supp (p g)) (supp (p f))
  rw [show (supp (p g) ∩ supp (p f)).card = 3 from h.symm, ht.four] at hh
  omega

omit [Fintype κ] [DecidableEq κ] in
theorem Panel.nonstar_edge (h : Panel p f g) (hi : p f i ≠ 0) (hg : p g i ≠ 0) :
    ∃ j k, j ≠ k ∧ j ≠ i ∧ k ≠ i ∧ p f j ≠ 0 ∧ p f k ≠ 0 ∧
      p g j ≠ 0 ∧ p g k ≠ 0 := by
  let J := (supp (p f) ∩ supp (p g)).erase i
  have he : J.card = 2 := by
    unfold J
    rw [card_erase_of_mem (Finset.mem_inter.mpr ⟨in_supp.mpr hi,in_supp.mpr hg⟩),
      show (supp (p f) ∩ supp (p g)).card = 3 from h]
  obtain ⟨j,k,hjk,hJ⟩ := Finset.card_eq_two.mp he
  have hj := mem_erase.mp (show j ∈ J by rw [hJ]; simp)
  have hk := mem_erase.mp (show k ∈ J by rw [hJ]; simp)
  exact ⟨j,k,hjk,hj.1,hk.1,in_supp.mp (Finset.mem_inter.mp hj.2).1,
    in_supp.mp (Finset.mem_inter.mp hk.2).1,in_supp.mp (Finset.mem_inter.mp hj.2).2,
    in_supp.mp (Finset.mem_inter.mp hk.2).2⟩

/-- Unique neighboring tetrahedron across the opposite face, and a
cyclic edge link for every incident pair. -/
structure Paired (p : κ → α → ℂ) : Prop where
  opposite : ∀ f i, p f i ≠ 0 → ∃! g, Panel p f g ∧ p g i = 0
  wheel : ∀ j k, j ≠ k → shares p j k → Nonempty (Wheel p j k)

structure Exit (p : κ → α → ℂ) (i : α) where
  next : κ → κ
  stays : ∀ f, p f i = 0 → next f = f
  leaves : ∀ f, p f i ≠ 0 → Panel p f (next f)
  off : ∀ f, p (next f) i = 0
  unique : ∀ f g, p f i ≠ 0 → Panel p f g → p g i = 0 → next f = g

omit [DecidableEq κ] in
theorem exit_exists (hp : Paired p) (i : α) : Nonempty (Exit p i) := by
  have step (f : κ) : ∃ g, (p f i = 0 → g = f) ∧ (p f i ≠ 0 → Panel p f g) ∧
      p g i = 0 ∧ ∀ h, p f i ≠ 0 → Panel p f h → p h i = 0 → g = h := by
    by_cases hf : p f i = 0
    · exact ⟨f, fun _ => rfl, fun h => (h hf).elim, hf,
        fun _ h => (h hf).elim⟩
    obtain ⟨g, hg, hu⟩ := hp.opposite f i hf
    exact ⟨g,fun h => (hf h).elim, fun _ => hg.1, hg.2,
      fun h _ he hz => (hu h ⟨he,hz⟩).symm⟩
  choose e he using step
  exact ⟨⟨e, fun f => (he f).1, fun f => (he f).2.1,
    fun f => (he f).2.2.1, fun f => (he f).2.2.2⟩⟩

end TensorFrontiers.TR10.Cubic.Normalize
