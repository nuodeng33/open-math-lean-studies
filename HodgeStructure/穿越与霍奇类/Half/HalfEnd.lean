import HalfFusion
import HalfReal

noncomputable section
open Finset StructureCompetition SupportChoice
namespace HalfTest

variable {ι J D : Type} [Fintype ι] [DecidableEq ι] {Y : D → Type}
variable (P : J → Submodule ℝ (ι → ℝ)) (F : ∀ d, ℝ → Y d → V ι → ℝ)

theorem recover [Nonempty J] (hd : Directed (· ≤ ·) P)
    (hu : ∀ a, ∃ d, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
      ∃ y, ∀ s : Finset ι, F d t y (bits s) ≤ strategyErr (reSpan P) a (bits s) + ε)
    (h : (⨆ j, P j) = ⊤) : uniform F := by
  obtain ⟨a,ha⟩ := fusion P hd
  rw [h] at ha
  obtain ⟨d,hg⟩ := hu a
  refine ⟨d,fun t ht ε he => ?_⟩
  obtain ⟨y,hy⟩ := hg t ht ε he
  refine ⟨y,fun s => ?_⟩
  have hz : bits s ∈ reSpan P a := by simp [reSpan,ha]
  have h' := hy s
  rw [strategyErr_eq_infDist_S,Metric.infDist_zero_of_mem hz,zero_add] at h'
  exact h'

theorem necessary
    (hl : ∀ d, ∃ t : ℝ, 0 < t ∧ ∀ y, ∃ a,
      ∀ s : Finset ι, strategyErr (reSpan P) a (bits s) ≤ F d t y (bits s))
    (h : adaptive F) : (⨆ j, P j) = ⊤ := by
  by_contra he
  obtain ⟨s,hs⟩ := blocker P he
  obtain ⟨d,hy⟩ := h s
  obtain ⟨t,ht,hb⟩ := hl d
  obtain ⟨y,hsmall⟩ := hy t ht
  obtain ⟨a,ha⟩ := hb y
  exact hsmall.not_ge ((hs a).trans (ha s))

theorem decision [Nonempty J] (hd : Directed (· ≤ ·) P)
    (hl : ∀ d, ∃ t : ℝ, 0 < t ∧ ∀ y, ∃ a,
      ∀ s : Finset ι, strategyErr (reSpan P) a (bits s) ≤ F d t y (bits s))
    (hu : ∀ a, ∃ d, ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
      ∃ y, ∀ s : Finset ι, F d t y (bits s) ≤ strategyErr (reSpan P) a (bits s) + ε) :
    ((⨆ j, P j) = ⊤ ↔ adaptive F) ∧ (adaptive F ↔ uniform F) :=
  ⟨⟨fun h => adapt F (recover P F hd hu h),necessary P F hl⟩,
    ⟨fun h => recover P F hd hu (necessary P F hl h),adapt F⟩⟩

theorem atLevel [Nonempty J] (U : J → Submodule ℂ (V ι))
    (hp : ∀ a, Proper (rows U a)) (h2 : Pair (rows U)) (h3 : Triple (rows U))
    {T : Type} (C : T → V ι → ℝ)
    (hl : ∀ y, ∃ a, ∀ x ∈ cube ι, strategyErr (rows U) a x ≤ C y x)
    (hu : ∀ a, ∀ ε : ℝ, 0 < ε → ∃ y, ∀ x ∈ cube ι, C y x ≤ strategyErr (rows U) a x + ε)
    {j : ℕ} (hj : 1 ≤ j) : level C (cube ι) j = profile j :=
  (transfer compact inhabited hj hl hu).trans ((profile_eq U hp h2 h3).1 j hj)

end HalfTest
