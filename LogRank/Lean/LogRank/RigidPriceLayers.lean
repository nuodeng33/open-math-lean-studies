module

public import LogRank.LayersCounts
import Mathlib.Combinatorics.SetFamily.LYM

/-! Equality of two successive cumulative layer densities forces
all earlier layers to have full size, provided the next layer is nonempty. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Layers

open Finset
open scoped FinsetFamily

variable {r d : ℕ} {F : Finset (Finset (Fin r))}

private def atLevel (F : Finset (Finset (Fin r))) (d : ℕ) :=
  F.filter fun T => T.card = d

private theorem mass_sum (F : Finset (Finset (Fin r))) (d : ℕ) :
    mass F d = ∑ j ∈ range (d+1), (atLevel F j).card := by
  simpa only [atLevel,mass,mem_range,Nat.lt_succ_iff] using
    (sum_card_fiberwise_eq_card_filter F (range (d+1)) Finset.card).symm

private theorem local_ratio (h : lower F) (k : ℕ) :
    (atLevel F (k+1)).card * (k+1) ≤ (atLevel F k).card * (r-k) := by
  have hl : ((atLevel F (k+1) : Finset _) : Set (Finset (Fin r))).Sized (k+1) :=
    fun _ hu => (mem_filter.mp hu).2
  have hsub : ∂ (atLevel F (k+1)) ⊆ atLevel F k := by
    intro S hS
    obtain ⟨T,hT,hST,hc⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hS
    obtain ⟨hT,ht⟩ := mem_filter.mp hT
    exact mem_filter.mpr ⟨h hT hST,by omega⟩
  by_cases he : atLevel F (k+1) = ∅
  · simp [he]
  obtain ⟨S,hS⟩ := ne_empty_iff_nonempty.mp he
  have hr : k+1 ≤ r := by
    rw [← (mem_filter.mp hS).2]
    simpa using card_le_univ S
  refine (local_lubell_yamamoto_meshalkin_inequality_mul hl).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul (card_le_card hsub) (by omega)

private theorem layer_ratio (h : lower F) {j k : ℕ} (hj : j ≤ k) :
    (atLevel F k).card * r.choose j ≤ (atLevel F j).card * r.choose k := by
  induction k, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    calc
      _ = (atLevel F (k+1)).card * (k+1) * r.choose j := Nat.mul_right_comm _ _ _
      _ ≤ (atLevel F k).card * (r-k) * r.choose j :=
        Nat.mul_le_mul_right _ (local_ratio h k)
      _ = (atLevel F k).card * r.choose j * (r-k) := Nat.mul_right_comm _ _ _
      _ ≤ (atLevel F j).card * r.choose k * (r-k) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_assoc,← Nat.choose_succ_right_eq,← Nat.mul_assoc]

private theorem top_full (h : lower F) (h₀ : 0 < mass F 0)
    (he : mass F (d+1) * volume r d = mass F d * volume r (d+1)) :
    r.choose (d+1) ≤ (atLevel F (d+1)).card := by
  have ht : (atLevel F (d+1)).card * volume r d = mass F d * r.choose (d+1) := by
    rw [mass_sum,mass_sum,sum_range_succ,volume_succ,Nat.add_mul,Nat.mul_add] at he
    rw [mass_sum]
    exact Nat.add_left_cancel he
  rw [mass_sum,volume,Finset.sum_mul,Finset.mul_sum] at ht
  rw [mass_sum,sum_range_one] at h₀
  by_contra! hn
  apply ht.not_lt
  apply sum_lt_sum (fun j hj => layer_ratio h (Nat.le_of_lt (mem_range.mp hj)))
  refine ⟨0,mem_range.mpr (Nat.succ_pos _),?_⟩
  rw [show r.choose 0 = 1 by simp,Nat.mul_one]
  exact hn.trans_le (Nat.le_mul_of_pos_left _ h₀)

theorem rigid_mass (h : lower F) (h₀ : 0 < mass F 0) (hr : d < r)
    (he : mass F (d+1) * volume r d = mass F d * volume r (d+1))
    {k : ℕ} (hk : k ≤ d+1) : volume r k ≤ mass F k := by
  rw [volume,mass_sum]
  apply sum_le_sum
  intro j hj
  have hj' := (Nat.le_of_lt_succ (mem_range.mp hj)).trans hk
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show d+1 ≤ r from hr))
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_right _ (top_full h h₀ he)).trans (layer_ratio h hj')

end LogRank.Layers
