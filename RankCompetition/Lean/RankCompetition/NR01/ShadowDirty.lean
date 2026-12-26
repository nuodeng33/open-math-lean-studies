module

public import RankCompetition.NR01.ShadowPressure

/-!
# Counting pivots into unselected vertices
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


theorem active_upper {H : Fin n → Fin r → ℝ}
    (hd : finrank ℝ W = d) (hs : ∀ x : Points W b, BasisSet W (active x.val))
    (hf : ∀ i, Feasible W b (H i)) (i : Fin n) : (active (H i)).card ≤ d := by
  obtain ⟨v,hv⟩ := vertex_above (hf i)
  exact (card_le_card hv).trans_eq ((hs v).card.trans hd)

theorem visible_counts {H : Fin n → Fin r → ℝ} (hinj : Function.Injective H)
    (hd : finrank ℝ W = d) (hs : ∀ x : Points W b, BasisSet W (active x.val))
    (hf : ∀ i, Feasible W b (H i)) (hc : ∀ i, (active (H i)).card = d)
    (hW : NoRay W) :
    ∃ X : Finset (Fin n), Available H d X ∧
      X.card ≤ d * (Fintype.card (Points W b) - n) := by
  have point (i : Fin n) : Vertex W b (H i) := by
    obtain ⟨v,hv⟩ := vertex_above (hf i)
    have he := eq_of_subset_of_card_le hv (by rw [(hs v).card,hd,hc])
    exact ⟨hf i,by rw [he]; exact v.property.2⟩
  let e : Fin n → Points W b := fun i => ⟨H i,point i⟩
  have ei : Function.Injective e := fun _ _ he => hinj (congrArg Subtype.val he)
  let Z := (univ.image e)ᶜ
  have hz : Z.card = Fintype.card (Points W b) - n := by
    rw [show Z = (univ.image e)ᶜ from rfl,card_compl,card_image_of_injective _ ei,
      card_univ,Fintype.card_fin]
  let B := Z.biUnion neighbors
  have hB : B.card ≤ d * (Fintype.card (Points W b) - n) := by
    have hh := sum_le_sum (s := Z) (fun x _ => (neighbors_card hs hW x).le)
    rw [sum_const,smul_eq_mul,hz,hd,mul_comm] at hh
    exact card_biUnion_le.trans hh
  let X := univ.filter fun i => e i ∈ B
  have hX : X.card ≤ B.card := by
    rw [← card_image_of_injective X ei]
    apply card_le_card
    intro z hz'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz'
    exact (mem_filter.mp hi).2
  refine ⟨X,⟨hc,?_⟩,hX.trans hB⟩
  intro i hi s hs'
  obtain ⟨D,hD⟩ := directions_of_basis hs
  obtain ⟨y,_,_,_,hy,hk,_⟩ := hD.pivot hW (e i) hs'
  have hy' : y ∈ univ.image e := by
    by_contra hn
    have hl : Linked (e i) y := ⟨s,hs',hy,hk⟩
    have hl' := hl.reverse ((hs (e i)).card.trans (hs y).card.symm)
    exact hi (mem_filter.mpr ⟨mem_univ _,mem_biUnion.mpr
      ⟨y,mem_compl.mpr hn,mem_neighbors.mpr hl'⟩⟩)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy'
  exact ⟨j,hy,fun _ h => hk _ (mem_erase.mp h).2 (mem_erase.mp h).1⟩

variable [NeZero n]

omit [NeZero n] in
theorem product_rev (p : Pair n r) (a i : Fin n) :
    ∑ s, p.U a.rev s * p.H i s = slack n a i := by
  rw [p.prod,← Gon.rev_entry,Fin.rev_rev]

omit [NeZero n] in
theorem supports_injective (p : Pair n r) (hn : 3 ≤ n) :
    Function.Injective (fun i => active (p.H i)) := by
  intro i j he
  change active (p.H i) = active (p.H j) at he
  by_contra h
  obtain ⟨a,ha,hj⟩ := sepRow hn h
  rw [← product_rev p] at ha hj
  apply ha.ne'
  apply sum_eq_zero
  intro s _
  by_cases hz : p.H i s = 0
  · exact mul_eq_zero_of_right _ hz
  have hz' : p.H j s ≠ 0 := fun e => hz (mem_active.mp (he.symm ▸ mem_active.mpr e))
  exact mul_eq_zero_of_left ((mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun k _ => mul_nonneg (p.u_nn a.rev k) (p.h_nn j k))).mp hj s (mem_univ _))).resolve_right hz') _

omit [NeZero n] in
theorem columns_injective (p : Pair n r) (hn : 3 ≤ n) :
    Function.Injective p.H := fun _ _ e => supports_injective p hn (congrArg active e)

end RankCompetition.NR01.Odd.Cubic
