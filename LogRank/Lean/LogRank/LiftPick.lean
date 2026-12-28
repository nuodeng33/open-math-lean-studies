module

public import LogRank.LiftQuad

/-! Choose one positive scale simultaneously for every test and every retained order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {I : Type} {b t : ℕ} {τ ρ ε a L R : ℝ}

variable [Fintype I] [DecidableEq I] (P : Packed I b d s)

theorem Packed.initial (a : ℝ) :
    reduce s (ordinary (quad 0 (a • P.base 0))) = 0 := by
  have hg : DegreeLE (a • P.base 0) (Fintype.card I) :=
    fun w hw => by rw [Pi.smul_apply,P.fit.2.1 0 w hw,smul_zero]
  rw [quad,zero_smul,add_zero,ordinary_product hg hg P.size,← sq,ordinary_smul,map_pow,
    map_mul,mul_pow,P.nil,mul_zero]

theorem Packed.pick (hρ : ρ ≠ 0) (a : ℝ) (hε : 0 < ε) {c : ℝ → ℝ}
    (hc : Continuous c) (h0 : c 0 = 0) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ |c τ| ≤ ε ∧ en (P.image τ) ≤ en (P.image 0)+1 ∧
      ∀ t ≤ s, ∀ H : Op (Key I b) d, Moment.Contractive H →
        (∀ i, H.col i ∈ positive (lifted I b ρ τ) ∅) →
        en (Square.read H (quad (c τ) (raw ρ⁻¹ a (P.image τ))) t) < ε^2 := by
  let Q := fun τ => quad (c τ) (a • P.base τ)
  have hQ : Continuous Q := by
    have hu := P.fit.1.const_smul a
    exact (continuous_concat hu hu).add (hc.smul hu)
  have hf : reduce s (ordinary (Q 0)) = 0 := by
    dsimp only [Q]
    rw [h0,P.initial]
  have hd : 1 ≤ d := P.slots.trans ((Nat.le_add_right _ s).trans P.length)
  have hw := lift_all (P := fun τ => quad (c τ) (raw ρ⁻¹ a (P.image τ)))
    hd hρ hQ hf hε (fun τ _ ht => P.quad_sums hρ a (c τ) τ ht)
  have hs : ∀ᶠ τ : ℝ in 𝓝 0, τ < 1 := gt_mem_nhds zero_lt_one
  have hm : ∀ᶠ τ : ℝ in 𝓝 0, |c τ| < ε :=
    hc.abs.continuousAt.eventually (gt_mem_nhds (by simpa only [h0,abs_zero] using hε))
  have hn : ∀ᶠ τ : ℝ in 𝓝 0, en (P.image τ) < en (P.image 0)+1 :=
    (cont_en P.cont).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  have h := (hs.and (hm.and (hn.and hw))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hpos : ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ,ht,ht',h₁,h₂,h₃⟩ := (hpos.and h).exists
  exact ⟨τ,ht,ht'.le,h₁.le,h₂.le,h₃⟩

end LogRank.NilTest
