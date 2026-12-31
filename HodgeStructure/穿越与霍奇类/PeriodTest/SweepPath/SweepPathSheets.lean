import SweepPathGraph

namespace SweepPath
open Set Topology
variable {J Y : Type*} [TopologicalSpace Y] [T2Space Y] [Countable J]
    (a : J → unitInterval → Y)

theorem trace_unique (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t)
    (g : unitInterval → unitInterval × Y) (hg : Continuous g)
    (fits : ∀ t, g t ∈ actual a) :
    ∃ j, ∀ t, (g t).2 = a j (g t).1 :=
  PeriodPath.choose_label (fun j t => a j (g t).1)
    (fun j => (ha j).comp hg.fst) (fun t => sep (g t).1)
    _ hg.snd fits

theorem same_sheet (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t)
    {j k : J} {t s : unitInterval} :
    JoinedIn (actual a) (t,a j t) (s,a k s) ↔ j = k := by
  constructor
  · rintro ⟨γ,hγ⟩
    obtain ⟨i,hi⟩ := trace_unique a ha sep γ γ.continuous hγ
    have hj := hi 0
    have hk := hi 1
    rw [γ.source] at hj
    rw [γ.target] at hk
    exact (sep t hj).trans (sep s hk).symm
  · rintro rfl
    exact ((path_sheet a ha j).joinedIn _ ⟨t,rfl⟩ _ ⟨s,rfl⟩).mono (within a j)

theorem components (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) (j : J) (t : unitInterval) :
    pathComponentIn (actual a) (t,a j t) = sheet a j := by
  ext ⟨s,y⟩
  constructor
  · intro h
    obtain ⟨k,rfl⟩ : ∃ k, y = a k s := by
      obtain ⟨γ,hγ⟩ := h
      have h1 := hγ 1
      rw [γ.target] at h1
      exact h1
    have h' := (same_sheet a ha sep).mp h
    subst k
    exact ⟨s,rfl⟩
  · rintro ⟨s',h⟩
    change JoinedIn (actual a) _ _
    rw [← h]
    exact (same_sheet a ha sep).mpr rfl

theorem fails_path [Nontrivial J] (ha : ∀ j, Continuous (a j))
    (sep : ∀ t, Function.Injective fun j => a j t) : ¬ IsPathConnected (actual a) := by
  intro h
  obtain ⟨j,k,hne⟩ := exists_pair_ne J
  exact hne ((same_sheet a ha sep).mp
    (h.joinedIn (0,a j 0) ⟨j,rfl⟩ (1,a k 1) ⟨k,rfl⟩))

theorem path_image {D : Type*} [TopologicalSpace D] {U : Set D}
    (ha : ∀ j, Continuous (a j)) (sep : ∀ t, Function.Injective fun j => a j t)
    (f : D → unitInterval × Y) (hf : Continuous f) (hu : IsPathConnected U)
    (fits : MapsTo f U (actual a)) : ∃ j, f '' U ⊆ sheet a j := by
  have him := hu.image hf
  have sub : f '' U ⊆ actual a := image_subset_iff.mpr fits
  obtain ⟨⟨t,y⟩,hx⟩ := him.nonempty
  obtain ⟨j,rfl⟩ : ∃ j, y = a j t := sub hx
  refine ⟨j,?_⟩
  rw [← components a ha sep j t]
  exact fun z hz => (him.joinedIn _ hx _ hz).mono sub

end SweepPath
