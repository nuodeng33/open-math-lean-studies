module

public import LogRank.TagTube

/-! All the prescribed strict tests survive minimization at a common positive scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]
variable {p : Key Z d → ℝ} (M : Marks J p k θ)
variable [DecidableEq J] {z : X → Z → ℝ} {x : X}

theorem promote {T : Finset ℕ} (hk : 1 ≤ k) (hd : k+k ≤ d) (hL : L ≠ 0) (hx : z x = 0)
    (hp : DegreeLE p k) (he : en p < 1)
    (hm : ∀ l ∈ T, ∀ H : Op Z d, Moment.Contractive H →
      (∀ i, H.col i ∈ positive z x) → en (Square.read H (residue L θ p) l) < ε^2*(1+Angle.mass H)) :
    ∃ (t : ℝ) (v : Key (Z ⊕ J) d → ℝ), 0 < t ∧ DegreeLE v k ∧ en v ≤ 1 ∧
      Minimal k (tagged M z L t) L v ∧ agrees M z L t v ∧
      ∀ l ∈ T, ∀ H : Op (Z ⊕ J) d, Moment.Contractive H →
        (∀ i, H.col i ∈ positive (tagged M z L t) (.inl x)) →
        en (Square.read H (residue L θ v) l) < ε^2*(1+Angle.mass H) := by
  have hw := (eventually_all_finite T.finite_toSet).mpr
    (fun l hl => tag_tube M hp hd (hm l hl))
  have ha : ∀ᶠ t : ℝ in 𝓝 0, en (up J p + correction M t) < 1 :=
    (cont_en (continuous_const.add (corr_cont M))).continuousAt.eventually
      (gt_mem_nhds (by simpa only [Pi.add_apply,corr_zero,add_zero,up_en] using he))
  have hb := (ha.and hw).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',h₀⟩ := (hc.and hb).exists
  obtain ⟨v,hv,hm',he',hall,h₁,h₂⟩ := marked_min M z hL ht.ne' hp
  have hn := h₁.trans ht'.le

  refine ⟨t,v,ht,hv,hn,hm',he',?_⟩
  intro l hl H hH hp'
  exact h₀ l hl v H hn hH ⟨hv,hall,h₂,hH,fun i =>
    ⟨tag_central (hp' i),clean_mem M (by omega) hL ht.ne' hx (hp' i)⟩⟩

theorem original {v : Key (Z ⊕ J) d → ℝ} (h : agrees M z L t v) (i : X) :
    Jet.eval (L⁻¹ • tagged M z L t (.inl i)) ⬝ᵥ v = Jet.eval (L⁻¹ • z i) ⬝ᵥ p := by
  rw [h,dotProduct_add,old_scaled,up_eval,corr_old,add_zero]
  rfl

end LogRank.NilTest
