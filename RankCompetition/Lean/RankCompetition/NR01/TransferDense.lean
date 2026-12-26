module

public import RankCompetition.NR01.TransferSmallSide

/-! A minimal subset violating a power-of-two bound by span
dimension has at most half its elements in any proper subspace.
The bound is strict except at the four-point base. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts

variable {I V : Type*} [Fintype I] {F : V → I → ℝ} {W U : Finset V}
  {m : ℕ}

def Abundant (F : V → I → ℝ) (m : ℕ) (W : Finset V) :=
  4 ≤ W.card ∧ m * 2^(dim F W) < 8 * W.card

def Minimal (F : V → I → ℝ) (m : ℕ) (W : Finset V) :=
  Abundant F m W ∧ ∀ U ⊂ W, ¬Abundant F m U

def Three (F : V → I → ℝ) := ∀ U : Finset V, 3 ≤ U.card → 3 ≤ dim F U

lemma dim_mono (F : V → I → ℝ) (hu : U ⊆ W) : dim F U ≤ dim F W :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (fun _ h => hu h)))

omit [Fintype I] in
lemma Abundant.minimize (h : Abundant F m W) : ∃ U ⊆ W, Minimal F m U := by
  let B := W.powerset.filter (Abundant F m)
  have hw : W ∈ B := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨U,hu,hm⟩ := B.exists_min_image card ⟨W,hw⟩
  obtain ⟨hu,ha⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hu
  refine ⟨U,hs,ha,?_⟩
  intro T ht hT
  exact (card_lt_card ht).not_ge (hm T (mem_filter.mpr
    ⟨mem_powerset.mpr (ht.1.trans hs),hT⟩))

lemma Minimal.size (h : Minimal F m W) (h₃ : Three F) (hm : 3 ≤ m) :
    8 * (W.card-1) ≤ m * 2^(dim F W) := by
  have hW := h.1.1
  by_cases he : W.card = 4
  · have hc := Nat.mul_le_mul hm (Nat.pow_le_pow_right
      (by decide : 0 < 2) (h₃ W (by omega)))
    exact le_trans (by rw [he]) hc
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < W.card)
  have hh := h.2 (W.erase x) (erase_ssubset hx)
  have hk : (W.erase x).card = W.card - 1 := card_erase_of_mem hx
  have hu : m * 2^(dim F (W.erase x)) ≥ 8 * (W.erase x).card :=
    le_of_not_gt fun ht => hh ⟨by omega,ht⟩
  rw [← hk]
  exact hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide : 0 < 2) (dim_mono F (erase_subset _ _))))

omit [Fintype I] in
lemma Minimal.half (h : Minimal F m W) (h₃ : Three F) (hm : 3 ≤ m)
    (hu : U ⊆ W) (hd : dim F U < dim F W) :
    2 * U.card < W.card ∨ (U.card = 2 ∧ W.card = 4) := by
  have hw := h.1.1
  by_cases hu' : U.card ≤ 2
  · omega
  left
  have hlow : 8*U.card ≤ m * 2^(dim F U) := by
    by_cases ht : U.card = 3
    · have hc := Nat.mul_le_mul hm (Nat.pow_le_pow_right
        (by decide : 0 < 2) (h₃ U (by omega)))
      exact le_trans (by rw [ht]) hc
    have hh : U ⊂ W := ssubset_iff_of_subset hu |>.mpr (by
      by_contra! he
      have hEq : U = W := Subset.antisymm hu (fun j hj => he j hj)
      rw [hEq] at hd
      exact lt_irrefl _ hd)
    exact le_of_not_gt fun ha => h.2 U hh ⟨by omega,ha⟩
  have hpow := Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show dim F U + 1 ≤ dim F W from hd))
  rw [pow_succ,← mul_assoc] at hpow
  have hh := h.1.2
  omega

lemma Minimal.vanish (h : Minimal F m W) (h₃ : Three F) (hm : 3 ≤ m)
    (f : (I → ℝ) →ₗ[ℝ] ℝ) (hf : ∃ x ∈ W, f (F x) ≠ 0) :
    2 * (W.filter (fun x => f (F x) = 0)).card ≤ W.card := by
  let U := W.filter (fun x => f (F x) = 0)
  have hu : U ⊆ W := filter_subset _ _
  have hle : hull F U ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (mem_filter.mp hx).2
  obtain ⟨x,hx,hf⟩ := hf
  have hd : dim F U < dim F W := by
    apply Submodule.finrank_lt_finrank_of_lt
    exact lt_of_le_not_ge (Submodule.span_mono (Set.image_mono (fun _ hv => hu hv)))
      (fun hh => hf (hle (hh (mem_hull hx))))
  change 2 * U.card ≤ W.card
  have := h.half h₃ hm hu hd
  omega

end RankCompetition.NR01.Transfer.SpanCuts
