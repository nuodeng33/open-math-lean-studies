module

public import LogRank.FacetFlowShift
public import LogRank.FacetFlowHot
public import LogRank.FacetFlowOuter

/-! Either both marginals can be trimmed or an update is affordable on a further restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {p q : Pair H L} {i : Y}

variable {d g n : ℕ} {M : Y → Matrix H (Fin n) ℝ} {N : Y → Matrix L (Fin n) ℝ}
    {r : Y → ℝ}

open TemperFlow

variable [Nonempty H] [Nonempty L]

theorem dichotomy (hk : 10^10 ≤ K) (hF : Contractive F) (hm : 0 < n)
    (hv : V ⊆ U) (hn : V.Nonempty) (hl : log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^50000)
    (hx : Tail K U x) (hy : Tail K U y) (ha : s ≤ 16*a)
    (hg : ∀ i ∈ V, Good K (p.act F (z i)) n a (M i) (N i) (r i))
    (hs : a^2 / (K:ℝ)^8 ≤ Graft.Score F (family V p.C M) (family V p.D N)) :
    display K s F ∨
      ∃ W ⊆ V, W.Nonempty ∧ log ((V.card:ℝ)/W.card) ≤ (K:ℝ)^13000 ∧
      ∃ u : ℝ, 1 / (K:ℝ)^12000 < u ∧ u ≤ 1 ∧ advances K x y z F p W u := by
  have hk' : 100 ≤ (K:ℝ) := by exact_mod_cast (show 100 ≤ K by omega)
  have hk2 : 2 ≤ (K:ℝ) := by linarith
  have hleft := fun i hi => (hg i hi).massU
  have hright := fun i hi => (hg i hi).massV
  obtain ⟨P,hp⟩ := trim hk2 (family V p.C M)
  obtain ⟨R,hr⟩ := trim hk2 (family V p.D N)
  by_cases h₁ : 1 / (K:ℝ)^12000 < loss P (family V p.C M)
  · obtain ⟨W,hw,hw',hwc,u,hu,hu',he⟩ := hot hk hx hv hn hl p.hc hleft hp h₁
    exact Or.inr ⟨W,hw,hw',hwc,u,hu,hu',cool_left y (le_trans (by positivity) hu.le)
      (fun j hj => hg j (hw hj)) hp.short he⟩
  by_cases h₂ : 1 / (K:ℝ)^12000 < loss R (family V p.D N)
  · obtain ⟨W,hw,hw',hwc,u,hu,hu',he⟩ := hot hk hy hv hn hl p.hd hright hr h₂
    exact Or.inr ⟨W,hw,hw',hwc,u,hu,hu',cool_right x (le_trans (by positivity) hu.le)
      (fun j hj => hg j (hw hj)) hr.short he⟩
  have : Nonempty (↥V) := hn.to_subtype
  obtain ⟨j,hj⟩ := hn
  have g₀ := hg j hj
  obtain ⟨he,ha',hb',ho,_⟩ := TemperFlow.paired hk' g₀.lo hF
    (family_mass p.hc hleft) (family_mass p.hd hright)
    (family_thin p.hc (fun j hj => (hg j hj).opU))
    (family_thin p.hd (fun j hj => (hg j hj).opV))
    hs hp hr (le_of_not_gt h₁) (le_of_not_gt h₂)
  exact Or.inl ⟨n,a,↥V,inferInstance,this,_,_,hm,g₀.count,ha,ha',hb',ho,he⟩

end LogRank.FacetFlow
