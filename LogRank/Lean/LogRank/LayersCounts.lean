module

public import LogRank.LayersCountsBase
import Mathlib.Combinatorics.SetFamily.LYM

/-! Local LYM controls cumulative layer counts against binomial volumes.
The same recurrence with shifted coefficients gives log-concavity of the volumes. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Layers

open Finset

open scoped FinsetFamily

variable {s t : ℕ} {F : Finset (Finset (Fin t))}

private theorem cumulative (a A : ℕ → ℕ)
    (h0 : a 0 ≤ A 0) (hs : ∀ j, A (j+1) = A j + a (j+1))
    (h : ∀ j, a (j+1) * (j+1) ≤ a j * (s-j)) (d : ℕ) :
    A (d+1) * volume s d ≤ A d * volume s (d+1) := by
  have hstep (j : ℕ) (hj : a j * volume s j ≤ A j * s.choose j) :
      a (j+1) * volume s j ≤ A j * s.choose (j+1) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      _ = a (j+1) * (j+1) * volume s j := by rw [Nat.mul_right_comm]
      _ ≤ a j * (s-j) * volume s j := Nat.mul_le_mul_right _ (h j)
      _ = a j * volume s j * (s-j) := by rw [Nat.mul_right_comm]
      _ ≤ A j * s.choose j * (s-j) := Nat.mul_le_mul_right _ hj
      _ = _ := by rw [Nat.mul_assoc, ← Nat.choose_succ_right_eq, ← Nat.mul_assoc]
  have hdiag (j : ℕ) : a j * volume s j ≤ A j * s.choose j := by
    induction j with
    | zero => simpa using h0
    | succ j ih =>
      rw [hs, volume_succ, Nat.mul_add, Nat.add_mul]
      exact Nat.add_le_add_right (hstep j ih) _
  rw [hs, volume_succ, Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add (Nat.le_refl _) (hstep d (hdiag d))

private def layer (F : Finset (Finset (Fin t))) (d : ℕ) :=
  F.filter fun a => a.card = d

private theorem mass_eq (F : Finset (Finset (Fin t))) (d : ℕ) :
    mass F d = ∑ j ∈ range (d+1), (layer F j).card := by
  have h := sum_card_fiberwise_eq_card_filter F (range (d+1)) Finset.card
  simpa only [layer, mass, mem_range, Nat.lt_succ_iff] using h.symm

private theorem layer_step (h : lower F) (ht : t ≤ s) (d : ℕ) :
    (layer F (d+1)).card * (d+1) ≤ (layer F d).card * (s-d) := by
  by_cases he : layer F (d+1) = ∅
  · simp [he]
  obtain ⟨a,ha⟩ := ne_empty_iff_nonempty.mp he
  have hd : d+1 ≤ t := by
    rw [← (mem_filter.mp ha).2]
    simpa using card_le_univ a
  have hl : ((layer F (d+1) : Finset _) : Set (Finset (Fin t))).Sized (d+1) :=
    fun _ hu => (mem_filter.mp hu).2
  have hsub : ∂ (layer F (d+1)) ⊆ layer F d := by
    intro b hb
    obtain ⟨c,hc,hbc,hcb⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hb
    obtain ⟨hc,hcd⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨h hc hbc, by omega⟩
  refine (local_lubell_yamamoto_meshalkin_inequality_mul hl).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul (card_le_card hsub) (by omega)

theorem mass_step (h : lower F) (ht : t ≤ s) (d : ℕ) :
    mass F (d+1) * volume s d ≤ mass F d * volume s (d+1) := by
  apply cumulative (fun j => (layer F j).card) (mass F) _ _ (layer_step h ht)
  · simp [mass_eq]
  intro j
  rw [mass_eq, mass_eq, sum_range_succ]

theorem volume_step (s d : ℕ) :
    volume s (d+2) * volume s d ≤ volume s (d+1) * volume s (d+1) := by
  apply cumulative (fun j => s.choose (j+1)) (fun j => volume s (j+1))
  · rw [volume_succ]; omega
  · exact fun j => volume_succ _ _
  intro j
  calc
    _ ≤ s.choose (j+2) * (j+2) := Nat.mul_le_mul_left _ (by omega)
    _ = s.choose (j+1) * (s-(j+1)) := Nat.choose_succ_right_eq _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end LogRank.Layers
