module

public import TensorFrontiers.TR19.Menu.Basic

/-!
# Optimal finite menus exist

Parametrize a menu of at most `j` strategies by a length-`j` tuple, allowing
repetition. Compactness of the direction space gives a minimizing tuple.
The proof compares tuples and the monograph's finite sets in both directions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TensorFrontiers.TR19.Menu

open StructureCompetition
open scoped RealInnerProductSpace

variable {d j : ℕ} (n : Fin d → ℕ)

private def point (hj : 1 ≤ j) (u : Fin j → Direction n) (T : Space n) : ℝ :=
  Finset.univ.inf' ⟨⟨0,hj⟩,Finset.mem_univ _⟩
    (fun i : Fin j => Real.sqrt (1 - ⟪T, atom n (u i)⟫ ^ 2))

private def worst (hj : 1 ≤ j) (u : Fin j → Direction n) : ℝ :=
  sSup (point n hj u '' K n)

private theorem joint (hj : 1 ≤ j) :
    Continuous (fun p : (Fin j → Direction n) × Space n => point n hj p.1 p.2) := by
  let f (i : Fin j) (p : (Fin j → Direction n) × Space n) :=
    Real.sqrt (1 - ⟪p.2, atom n (p.1 i)⟫ ^ 2)
  have hc (i : Fin j) : Continuous (f i) :=
    (continuous_const.sub
      ((continuous_snd.inner ((continuous_atom n).comp
        ((continuous_apply i).comp continuous_fst))).pow 2)).sqrt
  have hu : (Finset.univ : Finset (Fin j)).Nonempty := ⟨⟨0,hj⟩,Finset.mem_univ _⟩
  have he : (fun p : (Fin j → Direction n) × Space n => point n hj p.1 p.2) =
      Finset.univ.inf' hu f := by
    funext p
    rw [Finset.inf'_apply]
    rfl
  rw [he]
  exact Continuous.finset_inf' hu fun i _ => hc i

private theorem continuous_worst (hj : 1 ≤ j) : Continuous (worst n hj) :=
  (K_compact n).continuous_sSup (f := point n hj) (joint n hj)

private theorem point_le_worst (hj : 1 ≤ j) (u : Fin j → Direction n) {T : Space n} (hT : T ∈ K n) :
    point n hj u T ≤ worst n hj u := by
  have hc : Continuous (point n hj u) := by
    let f (i : Fin j) (T : Space n) := Real.sqrt (1 - ⟪T, atom n (u i)⟫ ^ 2)
    have hu : (Finset.univ : Finset (Fin j)).Nonempty := ⟨⟨0,hj⟩,Finset.mem_univ _⟩
    have he : point n hj u = Finset.univ.inf' hu f := by
      funext T
      rw [Finset.inf'_apply]
      rfl
    rw [he]
    exact Continuous.finset_inf' hu (fun i _ =>
      (continuous_const.sub ((continuous_id.inner continuous_const).pow 2)).sqrt)
  exact le_csSup ((K_compact n).image hc).bddAbove ⟨T,hT,rfl⟩

private theorem padded (hj : 1 ≤ j) (D : Finset (Direction n)) (hne : D.Nonempty)
    (hcard : D.card ≤ j) :
    ∃ u : Fin j → Direction n, worst n hj u ≤ menuErr (S n) (K n) D hne := by
  classical
  obtain ⟨x,hx⟩ := hne
  let e : D ↪ Fin j := D.equivFin.toEmbedding.trans (Fin.castLEEmb hcard)
  let u : Fin j → Direction n := Function.extend e Subtype.val (fun _ => x)
  refine ⟨u,?_⟩
  have hK : (K n).Nonempty := ⟨atom n x, atom_mem n x⟩
  apply csSup_le (hK.image _)
  rintro _ ⟨T,hT,rfl⟩
  apply le_trans _ (menuPointErr_le_menuErr (S n) (K_compact n) D ⟨x,hx⟩ hT)
  apply Finset.le_inf'
  intro y hy
  have hu : u (e ⟨y,hy⟩) = y := e.injective.extend_apply Subtype.val (fun _ => x) ⟨y,hy⟩
  rw [strategy_error n hT, ← hu]
  exact Finset.inf'_le _ (Finset.mem_univ _)

/-- The infimum over all menus of size at most `j` is a minimum. -/
theorem W_attained (hn : ∀ i, 0 < n i) (j : ℕ) (hj : 1 ≤ j) :
    ∃ (D : Finset (Direction n)) (hne : D.Nonempty),
      D.card ≤ j ∧ menuErr (S n) (K n) D hne = W (S n) (K n) j := by
  classical
  let _ : CompactSpace (Direction n) := direction_compact n
  let _ : Nonempty (Direction n) := direction_nonempty n hn
  obtain ⟨x⟩ := direction_nonempty n hn
  have hne : (Set.univ : Set (Fin j → Direction n)).Nonempty := ⟨fun _ => x, Set.mem_univ _⟩
  obtain ⟨u,-,hmin⟩ := isCompact_univ.exists_isMinOn hne (continuous_worst n hj).continuousOn
  let D := Finset.univ.image u
  have hD : D.Nonempty := Finset.image_nonempty.mpr ⟨⟨0,hj⟩,Finset.mem_univ _⟩
  have hcard : D.card ≤ j := Finset.card_image_le.trans (by simp)
  refine ⟨D,hD,hcard, le_antisymm ?_
    (W_le_menuErr (S n) (K_compact n) (K_nonempty n hn) D hD hcard)⟩
  apply le_trans (b := worst n hj u)
  · apply (menuErr_le_iff _ (K_nonempty n hn) D hD _ (K_compact n)).mpr
    intro T hT
    apply le_trans _ (point_le_worst n hj u hT)
    apply Finset.le_inf'
    intro i hi
    have hmem : u i ∈ D := Finset.mem_image_of_mem u hi
    rw [← strategy_error n hT]
    exact Finset.inf'_le _ hmem
  · apply le_csInf (W_set_nonempty (S n) (K n) hj)
    rintro _ ⟨F,hF,hc,rfl⟩
    obtain ⟨v,hv⟩ := padded n hj F hF hc
    exact (hmin (Set.mem_univ v)).trans hv

end TensorFrontiers.TR19.Menu
