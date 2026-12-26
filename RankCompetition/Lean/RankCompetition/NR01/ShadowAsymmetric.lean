module

public import RankCompetition.NR01.ShadowAsymmetricRows

/-!
# An asymmetric hidden vertex and singularity estimate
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

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}


theorem asymmetric (h : Side p V) (h' : Side p.flip T) (hn : 35 ≤ n)
    (hd : finrank ℝ (normal p V) = d) (hd' : finrank ℝ (normal p.flip T) = r+1-d)
    (hs : 1 ≤ d) (hr : d ≤ r) (ha : d ≤ 7) (hb : r+1-d ≤ 7)
    (hsim : ∀ x : Points (normal p V) p.base, BasisSet (normal p V) (active x.val))
    (hcover : PairCover (normal p V) p.base) (hex : Escape (normal p V) p.base d)
    (hv : Fintype.card (Points (normal p.flip T) p.flip.base) = n) :
    n ≤ 2 * (d * (Fintype.card (Points (normal p V) p.base) - n)) +
      19 * (singular (normal p.flip T) p.flip.base).card := by
  have h3 : 3 ≤ n := by omega
  obtain ⟨e,he⟩ := h.selected h3
  let F : Perimeter n r d := {
    size := h3
    dim := hr
    pos := hs
    H := fun i => (e i).val
    U := fun i => p.U i.rev
    nonneg := fun i => (e i).property.1.2
    row_nonneg := fun i => p.u_nn i.rev
    prod := by
      intro a i
      rw [← p.image_apply,he,column,← Gon.rev_entry,Fin.rev_rev]
  }
  have hU (i : Fin n) : F.U i = p.U i.rev := rfl
  obtain ⟨M⟩ := he.picture h h3
  have hcap (U : Finset (Fin r)) (hu : U.card = d+1) : (F.block U).card ≤ 5 := by
    by_contra! he'
    obtain ⟨P,hP⟩ := packet_of_block F hd hsim (fun i => (e i).property) hu he'
    exact (cap_packet hex hd M P).not_gt hP
  have hi : Function.Injective F.H := fun _ _ eq => e.injective (Subtype.ext eq)
  have hall (i : Fin n) : F.regular i := (hsim (e i)).card.trans hd
  obtain ⟨X,hX,hx⟩ := visible_counts hi hd hsim (fun i => (e i).property.1) hall (h.no_ray h3)
  obtain ⟨Z,hz,hZ⟩ := h'.rows h3 hd' hv F hU
  have hc := F.local_count hn ha hb (h.wide hcover F hU) hcap hall (Y := ∅)
    (fun i (hi' : i ∉ X) => ⟨hall _,hX.2 i hi'⟩)
    (fun i _ => hZ i) (fun i (hi' : i ∉ Z) => (hZ i hi').1)
  rw [card_empty,mul_zero,add_zero] at hc
  exact hc.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hz))

end RankCompetition.NR01.Odd.Cubic
