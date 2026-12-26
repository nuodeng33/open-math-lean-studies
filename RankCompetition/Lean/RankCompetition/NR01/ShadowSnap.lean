module

public import RankCompetition.NR01.ShadowPairCover

/-!
# Simple complementary slices up to two below a vertex cap
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}


/-- Near the cap, full pair coverage is enough for the lower bound.
Triples are required only at the cap itself. -/
structure Snap (W : Submodule ℝ (Fin r → ℝ)) (b : Fin r → ℝ) (d K : ℕ) : Prop where
  dim : finrank ℝ W = d
  upper : Fintype.card (Points W b) ≤ K
  simple : ∀ x : Points W b, BasisSet W (active x.val)
  pairs : PairCover W b

variable {K : ℕ}

theorem snap_of_generic (hb : ∀ i, 0 < b i) (hr : 3 ≤ r)
    (hd : finrank ℝ W = d) (hv : K ≤ Fintype.card (Points W b) + 2)
    (h : ∀ c, Generic W c → Fintype.card (Points W b) ≤ Fintype.card (Points W c) →
      Fintype.card (Points W c) ≤ K ∧ PairCover W c ∧
      (K ≤ Fintype.card (Points W c) → num W c 3 = r.choose 3)) : Snap W b d K := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic W b hb
  obtain ⟨e,he⟩ := hp.embedding hc hpos
  have hle := Fintype.card_le_of_embedding e
  obtain ⟨hmax,hpair,htr⟩ := h c hc hle
  refine ⟨hd,hle.trans hmax,hp.simple_if hc e he ?_,?_⟩
  · intro S hs
    by_cases ht : S.card ≤ 2
    · exact hpair _ ht
    exact faces_cover (k := 3) (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin,htr (by omega)]) (by omega)
  intro S hs
  obtain ⟨y,hy⟩ := hpair S hs
  obtain ⟨z,hz⟩ := hp.specialize hc y.property
  exact ⟨z,hy.trans hz⟩

theorem cover_of_triples (hr : 3 ≤ r)
    (ht : r.choose 3 + 2 < num W b 3 + r) : PairCover W b := by
  intro S hs
  obtain ⟨T,hst,_,htc⟩ := exists_subsuperset_card_eq (subset_univ S) hs
    (by rw [card_univ,Fintype.card_fin];omega)
  by_contra! hn
  let bad := Tᶜ.image fun j => insert j T
  have hinj : Set.InjOn (fun j => insert j T) (↑(Tᶜ) : Set (Fin r)) := by
    intro i hi j _ e
    have h : i ∈ insert j T := by rw [← show insert i T = insert j T from e]; simp
    exact (mem_insert.mp h).resolve_right (mem_compl.mp hi)
  have hbad : bad.card = r - 2 := by
    unfold bad
    rw [card_image_of_injOn hinj,card_compl,Fintype.card_fin,htc]
  have hdis : Disjoint (faces W b 3) bad := by
    apply disjoint_left.mpr
    intro U hu hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    obtain ⟨x,hx⟩ := (mem_faces.mp hu).2
    exact hn x (hst.trans ((subset_insert _ _).trans hx))
  have hsub : faces W b 3 ∪ bad ⊆ univ.powersetCard 3 := by
    intro U hu
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rcases mem_union.mp hu with h | h
    · exact (mem_faces.mp h).1
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    rw [card_insert_of_notMem (mem_compl.mp hj),htc]
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis,hbad,card_powersetCard,card_univ,Fintype.card_fin] at hle
  unfold num at ht
  omega

variable [NeZero n] {p : Pair n r} {T : Submodule ℝ (Fin r → ℝ)} {L : ℕ}

theorem Snap.combined (h : Snap W p.base d K) (h' : Snap T p.flip.base (r+1-d) L)
    (hn : 35 ≤ n) (hs : 2*(d+1) < n) (ht : 2*(r+1-d+1) < n)
    (hd : 1 ≤ d) (hu : d ≤ r)
    (hw : W ≤ p.bigDir) (hw' : T ≤ p.flip.bigDir)
    (hf : ∀ i, Feasible W p.base (p.H i)) (hf' : ∀ i, Feasible T p.flip.base (p.U i)) :
    n ≤ 2 * (d * (K - n) + (r+1-d) * (L - n)) := by
  have hl : SimpleSide p W d := ⟨hw,hf,h.dim,h.simple⟩
  have hr : SimpleSide p.flip T (r+1-d) := ⟨hw',hf',h'.dim,h'.simple⟩
  exact (hidden_pair_count p hn hs ht hd hu hl hr h.pairs h'.pairs).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h.upper _))
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right h'.upper _))))
end RankCompetition.NR01.Odd.Cubic
