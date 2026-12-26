module

public import RankCompetition.NR01.ShadowSnap

/-!
# Six- and seven-dimensional slices near the twelve-coordinate cap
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


variable {Q : Submodule ℝ (Fin 12 → ℝ)} {c : Fin 12 → ℝ}

theorem twelve_six_cap (hc : Generic Q c) (hQ : NoRay Q) (hd : finrank ℝ Q = 6)
    (hv : 109 ≤ Fintype.card (Points Q c)) :
    Fintype.card (Points Q c) ≤ 112 ∧ PairCover Q c ∧
      (112 ≤ Fintype.card (Points Q c) → num Q c 3 = Nat.choose 12 3) := by
  have he := hc.six_count hQ hd
  have h₁ := num_le Q c 1
  have h₂ := num_le Q c 2
  have h₃ := num_le Q c 3
  have hi := incidence Q c 2
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁
  rw [Fintype.card_fin,show Nat.choose 12 2 = 66 by decide] at h₂
  rw [Fintype.card_fin,show Nat.choose 12 3 = 220 by decide] at h₃
  rw [Fintype.card_fin] at hi
  norm_num at hi
  refine ⟨by omega,cover_of_triples (by decide) ?_,?_⟩
  · rw [show Nat.choose 12 3 = 220 by decide]; omega
  rw [show Nat.choose 12 3 = 220 by decide]; omega

theorem twelve_seven_cap (hc : Generic Q c) (hQ : NoRay Q) (hd : finrank ℝ Q = 7)
    (hv : 109 ≤ Fintype.card (Points Q c)) :
    Fintype.card (Points Q c) ≤ 112 ∧ PairCover Q c ∧
      (112 ≤ Fintype.card (Points Q c) → num Q c 3 = Nat.choose 12 3) := by
  have he := hc.seven_count hQ hd
  have hz : num Q c 0 = 1 := by
    obtain ⟨x⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Points Q c) by omega)
    have hpos : 0 < num Q c 0 :=
      card_pos.mpr ⟨∅,mem_faces.mpr ⟨rfl,x,empty_subset _⟩⟩
    have h := num_le Q c 0
    rw [Nat.choose_zero_right] at h
    omega
  have hsum := sum_le_sum (s := (univ : Finset (Fin 12)))
    (fun i _ => through_weight hc hd (Fintype.card_fin _) i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin,through_sum,through_sum,through_sum] at hsum
  have h₁ := num_le Q c 1
  have h₂ := num_le Q c 2
  have h₃ := num_le Q c 3
  rw [Fintype.card_fin,Nat.choose_one_right] at h₁
  rw [Fintype.card_fin,show Nat.choose 12 2 = 66 by decide] at h₂
  rw [Fintype.card_fin,show Nat.choose 12 3 = 220 by decide] at h₃
  refine ⟨by omega,cover_of_triples (by decide) ?_,?_⟩
  · rw [show Nat.choose 12 3 = 220 by decide]; omega
  rw [show Nat.choose 12 3 = 220 by decide]; omega

theorem twelve_snap (hQ : NoRay Q) (hb : ∀ i, 0 < c i) (hd : finrank ℝ Q = d)
    (hw : d = 6 ∨ d = 7) (hv : 110 ≤ Fintype.card (Points Q c)) : Snap Q c d 112 := by
  apply snap_of_generic hb (by decide) hd (by omega)
  intro y hy hle
  rcases hw with rfl|rfl
  · exact twelve_six_cap hy hQ hd (by omega)
  exact twelve_seven_cap hy hQ hd (by omega)

variable [NeZero n]

theorem min_six (p : Pair n 12) (hn : 73 ≤ n) : 6 ≤ finrank ℝ p.dir := by
  obtain ⟨c,hc,hpos,hp⟩ := exists_generic p.dir p.base p.base_pos
  obtain ⟨e,_⟩ := hp.embedding hc hpos
  have hv := (p.count_le (by omega)).trans (Fintype.card_le_of_embedding e)
  by_contra! h
  have := hc.twelve_low (p.no_ray (by omega)) (Fintype.card_fin 12) (by omega)
  omega

theorem twelve_dimensions (p : Pair n 12) (hn : 73 ≤ n) :
    finrank ℝ p.bigDir + finrank ℝ p.flip.dir = 13 ∧
    6 ≤ finrank ℝ p.bigDir ∧ 6 ≤ finrank ℝ p.flip.dir := by
  have h3 : 3 ≤ n := by omega
  have := p.enlarged_dim h3
  have := p.flip.mass_dim h3
  have := p.big_dim h3
  have := p.mass_dim h3
  have := min_six p hn
  have := min_six p.flip hn
  have := Submodule.finrank_mono p.subset_enlarged
  omega
end RankCompetition.NR01.Odd.Cubic
