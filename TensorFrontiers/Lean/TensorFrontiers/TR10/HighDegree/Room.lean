module

public import TensorFrontiers.TR10.HighDegree.Packing

/-! The strict and boundary dimension cases for a minimal sufficient set of slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {m : Family d n r} {x : Config d n} {I J : Finset (Fin d)} {i : Fin d}

/-- At the endpoint we use one extra dimension in a partial span containing
a slot whose affine derivative image has rank at least three. -/
theorem Minimal.extra (h : Minimal m x I) (hJ : J ⊆ I) (hi : i ∈ J)
    (he : 3 ≤ finrank ℂ (dirs m x {i})) :
    J.card + 2 ≤ finrank ℂ (dirs m x J) := by
  have hx (K : Finset (Fin d)) (hK : K ⊆ I) (hiK : i ∉ K) :
      K.card + 3 ≤ finrank ℂ (dirs m x (insert i K)) := by
    induction K using Finset.induction_on with
    | empty => rw [Finset.card_empty, Nat.zero_add]; exact he
    | @insert j K hj ih =>
      have hjI := hK (mem_insert_self _ _)
      have hji : j ≠ i := fun hh => hiK (mem_insert.mpr (.inl hh.symm))
      have h0 := ih (Finset.Subset.trans (subset_insert _ _) hK)
        (fun e => hiK (mem_insert_of_mem e))
      have hsub : insert j (insert i K) ⊆ I := by
        rw [Finset.insert_comm]
        exact Finset.insert_subset (hJ hi) hK
      have hn : j ∉ insert i K := by simp [hj, hji]
      have h1 := step_cost (W := dirs m x) (fun _ _ e => dirs_mono e)
        (dirs_union m x) hsub hn
      have h2 := h.gap_pos hjI
      unfold gap at h2
      rw [card_insert_of_notMem hj, Finset.insert_comm i]
      omega
  have hh := hx (J.erase i) (Finset.Subset.trans (erase_subset _ _) hJ)
    (notMem_erase _ _)
  rw [Finset.insert_erase hi] at hh
  have := Finset.card_erase_add_one hi
  omega

/-- A bound on the maximal affine tangent dimension. This can be much lower
than the border rank in the statement that uses it. -/
def Ceiling (m : Family d n r) (a : ℕ) : Prop :=
  ∀ x, m x ≠ 0 → finrank ℂ (dirs m x univ) ≤ a

def Fat (m : Family d n r) (x : Config d n) (I : Finset (Fin d)) : Prop :=
  ∀ i ∈ I, 3 ≤ finrank ℂ (dirs m x {i})

/-- A strict dimensional margin suffices. At equality the only additional
requirement concerns generic one-slot images. -/
def Room (m : Family d n r) : Prop :=
  Ceiling m (d-1) ∨ (Ceiling m d ∧
    ∀ x I, Minimal m x I → Generic (fun z => Fat m z I))

theorem Room.ceiling (hr : Room m) : Ceiling m d := by
  rcases hr with h|h
  · exact fun y hy => le_trans (h y hy) (Nat.sub_le _ _)
  exact h.1

theorem Minimal.near (h : Minimal m x I) (hm : Continuous m) :
    ∀ᶠ y in 𝓝 x, Minimal m y I :=
  (h.toLarge.near hm).mono fun _ hy => ⟨hy, h.strict⟩

theorem Room.spare (hd : 3 ≤ d) (hr : Room m) (hm : Continuous m)
    (h : Minimal m x I) : 2 ≤ (Iᶜ).card := by
  rw [card_compl, Fintype.card_fin]
  rcases hr with hc | ⟨hc, hg⟩
  · have hb := hc x h.nz
    rw [← h.toLarge.all] at hb
    have := h.rank_bound
    omega
  obtain ⟨y, hy⟩ := hg x I h x _ (h.near hm)
  obtain ⟨hmin, hfat⟩ := hy.self_of_nhds
  have hb := hc y hmin.nz
  rw [← hmin.toLarge.all] at hb
  by_cases hn : I.Nonempty
  · obtain ⟨i, hi⟩ := hn
    have := hmin.extra (show I ⊆ I from le_rfl) hi (hfat i hi)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    omega

theorem Room.gap_lt (hd : 3 ≤ d) (hr : Room m) (hm : Continuous m)
    (h : Minimal m x I) (hfat : Ceiling m (d-1) ∨ Fat m x I)
    (hi : i ∈ I) (hne : (I.erase i).Nonempty) :
    gap m x I i < (Iᶜ).card := by
  rw [card_compl, Fintype.card_fin]
  have hb := hr.ceiling x h.nz
  rw [← h.toLarge.all] at hb
  have hh := hr.spare hd hm h
  rw [card_compl, Fintype.card_fin] at hh
  rcases hfat with hc | hf
  · have h' := hc x h.nz
    rw [← h.toLarge.all] at h'
    have he := h.gap_each hi
    omega
  obtain ⟨j, hj⟩ := hne
  have he := h.extra (erase_subset _ _) hj (hf j (mem_erase.mp hj).2)
  have := Finset.card_erase_add_one hi
  unfold gap
  omega

end TensorFrontiers.TR10.HighDegree
