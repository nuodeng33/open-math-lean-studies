module

public import RankCompetition.NR01.TransferFlagCount

/-! A graph and one forbidden set of any size. On restricting to a
subfamily, keep all fixed labels out of the recursion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}
  {W : Finset V} {s D : Finset I} {i j : I}

lemma budget_equivalence {n m : ℕ} :
    8*m^2 ≤ (8+n%2)*2^n ↔ 4*m ≤ budget (n+1) := by
  have e : budget (n+1)^2 = (8+n%2)*2^n*2 := by
    rw [budget_sq,pow_succ (2:ℕ) n]
    rcases Nat.mod_two_eq_zero_or_one n with h|h <;> rw [h] <;> split <;>
      omega
  constructor
  · intro h
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    rw [e,mul_pow]
    omega
  intro h
  have hf := Nat.pow_le_pow_left h 2
  rw [e,mul_pow] at hf
  omega

lemma budget_from_graph {n m : ℕ} (h : 3*m ≤ budget n) : 4*m ≤ budget (n+1) := by
  have hu := (budget_consecutive n).1
  omega

def localMask (s T : Finset I) := s.attach.filter fun i => i.val ∈ T

lemma mem_local {t : Finset I} {i : s} : i ∈ localMask s t ↔ i.val ∈ t :=
  mem_filter.trans (and_iff_right (mem_attach _ _))

lemma local_card (hd : D ⊆ s) : (localMask s D).card = D.card := by
  apply card_bij (fun i _ => i.val)
  · exact fun _ hi => mem_local.mp hi
  · exact fun _ _ _ _ he => Subtype.ext he
  exact fun j hj => ⟨⟨j,hd hj⟩,mem_local.mpr hj,rfl⟩

lemma Reversible.localize (h : Reversible A)
    (he : ∀ x ∈ W, ∀ y ∈ W, ∀ i, i ∉ s → (i ∈ A x ↔ i ∈ A y)) :
    Reversible (fun x : W => localMask s (A x.val)) := by
  obtain ⟨P,hp,h₁,h₂⟩ := h
  have hl (x y : W) (hu : localMask s (P x.val) ⊆ localMask s (A y.val)) :
      P x.val ⊆ A y.val := by
    intro i hi
    by_cases hh : i ∈ s
    · exact mem_local.mp (hu ((mem_local (i := (⟨i,hh⟩ : s))).mpr hi))
    exact (he _ x.property _ y.property i hh).mp (hp x.val hi)
  have hr (x y : W)
      (hu : localMask s (A x.val) \ localMask s (P x.val) ⊆ localMask s (A y.val)) :
      A x.val \ P x.val ⊆ A y.val := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    by_cases hh : i ∈ s
    · exact mem_local.mp (hu (mem_sdiff.mpr ⟨(mem_local (i := (⟨i,hh⟩ : s))).mpr hi,
        fun e => hn (mem_local.mp e)⟩))
    exact (he _ x.property _ y.property i hh).mp hi
  exact ⟨fun x => localMask s (P x.val),fun x _ hi => mem_local.mpr (hp x.val (mem_local.mp hi)),
    fun x y a b => Subtype.ext (h₁ x.val y.val (hl x y a) (hl y x b)),
    fun x y a b => Subtype.ext (h₂ x.val y.val (hr x y a) (hr y x b))⟩

namespace Conflicts

variable {g : Conflicts I}

def induce (g : Conflicts I) (s : Finset I) : Conflicts s where
  near i := localMask s (g.near i.val)
  refl i := mem_local.mpr (g.refl i.val)
  symm h := mem_local.mpr (g.symm (mem_local.mp h))

structure Extra (g : Conflicts I) (A : V → Finset I) (W : Finset V)
    (s D : Finset I) : Prop where
  big : 3 ≤ D.card
  inside : D ⊆ s
  fixed : ∀ x ∈ W, ∀ y ∈ W, ∀ i, i ∉ s → (i ∈ A x ↔ i ∈ A y)
  free : ∀ x ∈ W, ∀ i ∈ A x, ∀ j ∈ A x, j ∈ g.near i → i = j
  forbid : ∀ x ∈ W, ¬D ⊆ A x
  maximal : ∀ x ∈ W, ∀ i ∈ s,
    (∃ j ∈ g.neighbors s i, j ∈ A x) ∨ (i ∈ D ∧ D.erase i ⊆ A x)

lemma Extra.triple (h : g.Extra A W s D) (hr : Reversible A) (ht : D.card = 3) :
    4*W.card ≤ budget (s.card+1) := by
  have he : (g.induce s).Almost (fun x : W => localMask s (A x.val)) (localMask s D) := by
    refine ⟨(local_card h.inside).trans ht,?_,?_,?_⟩
    · intro x hx
      apply h.forbid _ x.property
      intro i hi
      exact mem_local.mp (hx ((mem_local (i := (⟨i,h.inside hi⟩ : s))).mpr hi))
    · intro x i hi j hj hu
      exact Subtype.ext (h.free _ x.property _ (mem_local.mp hi) _ (mem_local.mp hj)
        (mem_local.mp hu))
    intro x i
    rcases h.maximal _ x.property _ i.property with ⟨j,hj,hx⟩ | ⟨hi,hx⟩
    · exact Or.inl ⟨⟨j,(mem_inter.mp hj).2⟩,mem_local.mpr (mem_inter.mp hj).1,mem_local.mpr hx⟩
    right
    refine ⟨mem_local.mpr hi,?_⟩
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    exact mem_local.mpr (hx (mem_erase.mpr ⟨fun e => hn (Subtype.ext e),mem_local.mp hj⟩))
  have hu := he.count (hr.localize h.fixed)
  rw [Fintype.card_coe, Fintype.card_coe] at hu
  exact budget_equivalence.mp hu

lemma Extra.graph (h : g.Extra A W s D) {p q : I}
    (hp : p ∈ D) (hq : q ∈ D) (hn : p ≠ q) (he : q ∈ g.near p) :
    g.State A W s := by
  refine ⟨h.fixed,h.free,?_⟩
  intro x hx i hi
  rcases h.maximal x hx i hi with e | ⟨_,hs⟩
  · exact e
  by_cases h₁ : i = p
  · subst i
    exact ⟨q,mem_inter.mpr ⟨he,h.inside hq⟩,hs (mem_erase.mpr ⟨hn.symm,hq⟩)⟩
  by_cases h₂ : i = q
  · subst i
    exact ⟨p,mem_inter.mpr ⟨g.symm he,h.inside hp⟩,hs (mem_erase.mpr ⟨hn,hp⟩)⟩
  exact (hn (h.free x hx p (hs (mem_erase.mpr ⟨Ne.symm h₁,hp⟩)) q
    (hs (mem_erase.mpr ⟨Ne.symm h₂,hq⟩)) he)).elim

end Conflicts
end RankCompetition.NR01.Transfer
