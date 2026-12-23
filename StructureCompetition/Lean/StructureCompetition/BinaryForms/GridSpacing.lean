module

public import StructureCompetition.BinaryForms.GridSamples

/-! Count lifted sample points in any centered interval by enlarging it on the left by one mesh width. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {ι : Type*} {D : ℕ} {T U : Finset ι} {L s : ι → ℝ}

def recut (L s : ι → ℝ) (γ : ℝ) (i : ι) := L i+(chart γ (s i)-s i)

theorem recut_match (γ z t : ℝ) :
    cis (z-(chart γ t-t))^2=cis z^2 := by
  obtain ⟨k,hk⟩ := chart_shift γ t
  exact (doubled_angle _ _).mpr ⟨k,by linarith only [hk]⟩

theorem PackedIntervals.separated (h : PackedIntervals D T L) (s : ι → ℝ)
    (γ : ℝ) {i j : ι} (hi : i∈T) (hj : j∈T) (hne : i≠j)
    (hle : recut L s γ i≤recut L s γ j) : recut L s γ i+step D≤recut L s γ j := by
  by_contra! hh
  obtain ⟨z,hz,hz'⟩ := exists_between hh
  apply hne
  refine h.separate _ hi _ hj (z-(chart γ (s i)-s i)) ?_
    (z-(chart γ (s j)-s j)) ?_ ((recut_match _ _ _).trans (recut_match _ _ _).symm)
  · unfold recut at *
    exact ⟨by linarith only [hle,hz],by linarith only [hz']⟩
  unfold recut at *
  exact ⟨by linarith only [hz],by linarith only [hz',hle]⟩

theorem PackedIntervals.recut_set (h : PackedIntervals D T L) (s : ι → ℝ)
    (γ : ℝ) (hu : U⊆T) :
    (U.image (recut L s γ)).card=U.card ∧
      ∀ x∈U.image (recut L s γ), ∀ y∈U.image (recut L s γ), x<y → π≤D*(y-x) := by
  have hp := step_positive h.positive
  constructor
  · apply Finset.card_image_of_injOn
    intro i hi j hj he
    by_contra hne
    have hh := h.separated s γ (hu hi) (hu hj) hne he.le
    linarith only [hh,hp,he]
  intro x hx y hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  intro he
  rw [mul_comm (D:ℝ),←div_le_iff₀ (Nat.cast_pos.mpr h.positive : (0:ℝ)<D)]
  exact le_sub_iff_add_le'.mpr (h.separated s γ (hu hi) (hu hj)
    (ne_of_apply_ne _ he.ne) he.le)

theorem PackedIntervals.center_count (h : PackedIntervals D T L) (γ : ℝ)
    (hu : U⊆T) (hn : U.Nonempty) (hs : ∀ i∈U, s i∈Ioo (L i) (L i+step D))
    (a : ℝ) (he : ∀ i∈U, centerDist γ (s i)≤a) :
    (U.card-2:ℝ)*π≤2*D*a := by
  let V := U.image (recut L s γ)
  have hv : V.Nonempty := hn.image _
  have hl (z) (hz : z∈V) : z∈Icc (γ+π/2-a-step D) (γ+π/2+a) := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hh,hk⟩ := abs_le.mp (he i hi)
    unfold recut
    exact ⟨by linarith only [(hs i hi).2,hh],by linarith only [(hs i hi).1,hk]⟩
  obtain ⟨hc,hg⟩ := h.recut_set s γ hu
  have hm := separation_sum hv hg
  rw [show V.card=U.card from hc] at hm
  have hr := mul_le_mul_of_nonneg_left (sub_le_sub (hl _ (V.max'_mem hv)).2
    (hl _ (V.min'_mem hv)).1) (Nat.cast_nonneg D : 0≤(D:ℝ))
  linarith only [hm,hr,turns h.positive]

end
end StructureCompetition.BinaryForms
