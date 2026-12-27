module

public import RankCompetition.NR01.TransferNineCombination

/-! The genericity condition makes each four-coordinate
support a single line. Once one sign is known, a
positive vector fixes the other signs on that line. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset RankCompetition.NR01.Odd.Slice RankCompetition.NR01.Gale.Flag
open scoped Classical

namespace RankCompetition.NR01.Odd.Nine.Signs

variable {V : Submodule ℝ E} {p : Equiv.Perm Label} {q : Quad} {x y : E}

lemma Narrow.card (h : Narrow q p x) (g : General V) (hx : x ∈ V) (hn : x ≠ 0) :
    (support x).card = 4 ∧ ∀ j, q.contains (p j) ↔ x j ≠ 0 := by
  let U : Finset Label := {q.a,q.b,q.c,q.d}
  have hu : U.card ≤ 4 := (card_insert_le _ _).trans (by
    have h₁ := card_insert_le q.b ({q.c,q.d}:Finset Label)
    have h₂ := card_insert_le q.c ({q.d}:Finset Label)
    rw [card_singleton] at h₂
    omega)
  have hl : 4 ≤ (support x).card := by
    rw [support,card_compl,Fintype.card_fin]
    have := g.active_le hx hn
    omega
  have he (i : Label) : i ∈ U ↔ q.contains i := by
    simp only [U,mem_insert,mem_singleton,Quad.contains]
  have hs : (support x).image p ⊆ U := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact (he _).mpr (by by_contra h';exact mem_support.mp hj (h.off _ h'))
  have hm : (support x).image p = U :=
    eq_of_subset_of_card_le hs (by rw [card_image_of_injective _ p.injective];exact hu.trans hl)
  have hc := congrArg Finset.card hm
  rw [card_image_of_injective _ p.injective] at hc
  refine ⟨by omega,fun i => ?_⟩
  rw [← he,← hm,mem_image,← mem_support]
  exact ⟨fun ⟨j,hj,e⟩ => p.injective e ▸ hj,fun h => ⟨i,h,rfl⟩⟩

lemma Narrow.neg (h : Narrow q p x) : Narrow q p (-x) :=
  ⟨fun i hi => by rw [Pi.neg_apply,h.off i hi,neg_zero]⟩

def PositiveOn (q : Quad) (p : Equiv.Perm Label) (x : E) :=
  ∀ j, q.contains (p j) → 0 < x j

lemma Narrow.transfer (h : Narrow q p x) (h' : Narrow q p y) (g : General V)
    (hx : x ∈ V) (hy : y ∈ V) (hp : PositiveOn q p y)
    {i : Label} (hi : 0 < x i) : PositiveOn q p x := by
  have hm : q.contains (p i) := by by_contra h';exact hi.ne' (h.off i h')
  let z := y i • x - x i • y
  have hz : z ∈ V := V.sub_mem (V.smul_mem _ hx) (V.smul_mem _ hy)
  have hn : Narrow q p z := by
    refine ⟨fun j hj => ?_⟩
    simp [z,h.off _ hj,h'.off _ hj]
  have he : z = 0 := by
    by_contra ht
    have hu := ((hn.card g hz ht).2 i).mp hm
    exact hu (by simp [z,mul_comm])
  intro j hj
  have he' : y i*x j = x i*y j := sub_eq_zero.mp (congrFun he j)
  exact pos_of_mul_pos_right (he'.symm ▸ mul_pos hi (hp j hj)) (hp i hm).le

def Occurs (V : Submodule ℝ E) (p : Equiv.Perm Label) (m : ℕ) :=
  ∃ x ∈ V, (∀ j, 0 ≤ x j) ∧ ∀ j, m.testBit (p j).val = true ↔ x j ≠ 0

lemma Occurs.positive (h : Occurs V p q.number) :
    ∃ x ∈ V, Narrow q p x ∧ PositiveOn q p x := by
  obtain ⟨z,hz,hp,he⟩ := h
  have hh (i : Label) := (q.has (p i)).symm.trans (he i)
  exact ⟨z,hz,⟨fun i h => not_not.mp (fun he => h ((hh i).mpr he))⟩,
    fun i hi => (hp i).lt_of_ne (Ne.symm ((hh i).mp hi))⟩

end RankCompetition.NR01.Odd.Nine.Signs
