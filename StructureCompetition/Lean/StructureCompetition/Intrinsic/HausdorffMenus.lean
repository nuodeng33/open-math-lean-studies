module

public import StructureCompetition.Intrinsic.PathMenus
public import StructureCompetition.Perturbation

/-! Hausdorff matching of both test sets and all closed outputs gives finite and adaptive error bounds. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace FiniteMenus
open Classical
variable {X : Type} [PseudoMetricSpace X] {ι : Type}

open Metric
variable {A B : Set X} {δ η : ℝ}

lemma hd_le (hδ : 0 ≤ δ) (hd : hausdorffEDist A B ≤ ENNReal.ofReal δ) :
    hausdorffDist A B ≤ δ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq (ENNReal.toReal_ofReal hδ)

lemma nearby (hδ : 0 ≤ δ) (hd : hausdorffEDist A B ≤ ENNReal.ofReal δ)
    (hc : IsCompact B) (hn : B.Nonempty) (x : X) (hx : x ∈ A) :
    ∃ y ∈ B, dist x y ≤ δ := by
  obtain ⟨y,hy,minimal⟩ :=
    hc.exists_isMinOn hn (continuous_const.dist continuous_id).continuousOn
      (f := fun y => dist x y)
  have hf : hausdorffEDist A B ≠ ⊤ := (hd.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨y,hy,((le_infDist hn).mpr (fun {_} hz => minimal hz)).trans
    ((infDist_le_hausdorffDist_of_mem hx hf).trans (hd_le hδ hd))⟩

lemma strategy_bound (hη : 0 ≤ η) (hd : hausdorffEDist A B ≤ ENNReal.ofReal η)
    (x : X) : infDist x B ≤ infDist x A + η :=
  (infDist_le_infDist_add_hausdorffDist (hd.trans_lt ENNReal.ofReal_lt_top).ne).trans
    (add_le_add_right (hd_le hη hd) _)

theorem hausdorff_perturbation {τ : Type} [Nonempty ι] [Nonempty τ]
    (S : ι → Set X) (T : τ → Set X) (hs : ∀ i, (S i).Nonempty) (ht : ∀ j, (T j).Nonempty)
    (hA : IsCompact A) (na : A.Nonempty) (hB : IsCompact B) (nb : B.Nonempty)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hd : hausdorffEDist A B ≤ ENNReal.ofReal δ)
    (st : ∀ i, ∃ j, hausdorffEDist (closure (S i)) (closure (T j)) ≤ ENNReal.ofReal η)
    (ts : ∀ j, ∃ i, hausdorffEDist (closure (T j)) (closure (S i)) ≤ ENNReal.ofReal η) :
    (∀ j ≥ 1, |W S A j - W T B j| ≤ η + δ) ∧ |W_inf S A - W_inf T B| ≤ η + δ ∧
      |Gamma S A - Gamma T B| ≤ 2*(η + δ) := by
  have ab := nearby hδ hd hB nb
  have ba : ∀ y ∈ B, ∃ x ∈ A, dist y x ≤ δ :=
    nearby hδ (by rwa [hausdorffEDist_comm]) hA na
  have first : ∀ i, ∃ j, ∀ x ∈ B, strategyErr T j x ≤ strategyErr S i x + η := by
    intro i
    obtain ⟨j,hj⟩ := st i
    exact ⟨j,fun x _ => strategy_bound hη hj x⟩
  have second : ∀ j, ∃ i, ∀ x ∈ A, strategyErr S i x ≤ strategyErr T j x + η := by
    intro j
    obtain ⟨i,hi⟩ := ts j
    exact ⟨i,fun x _ => strategy_bound hη hi x⟩
  exact ⟨W_perturbation_bound S T hA na hB nb ab ba first second,
    W_inf_perturbation_bound S T hA na hB nb hs ht ab ba first second,
    Gamma_perturbation_bound S T hA na hB nb hs ht ab ba first second⟩

end FiniteMenus

end
end StructureCompetition.Intrinsic
