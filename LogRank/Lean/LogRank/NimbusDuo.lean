module

public import LogRank.NimbusScore
public import LogRank.Helio
public import LogRank.NimbusRoot

/-! The ordinary input price bounds both filters on one table. Their positive operators need not commute. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nimbus

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}
open Mica
variable {A B C : Op Z h} {M D t R₀ R₁ : ℝ} {m l : ℕ}

def carrierCap (h : ℕ) (b R₀ R₁ : ℝ) :=
  R₀^2 * Flint.prior h + R₁^2 * (b^2*8)

def liftCap (j : ℕ) (b R₀ R₁ : ℝ) :=
  R₀^2 + R₁^2*(8*b^2*((16:ℝ)^j)^2)

def fee (h j l : ℕ) (δ ξ b R₀ R₁ : ℝ) :=
  scalePrice h l δ ξ (carrierCap h b R₀ R₁) (liftCap j b R₀ R₁)

theorem cost_slab (hj : j ≤ N) (z : Fin n → Ray u N j) (hz : (n:ℝ)*a^2 ≤ b^2) :
    ∃ C, slab atom z a = kernel u * C ∧ Cost C (8*b^2*((16:ℝ)^j)^2) := by
  obtain ⟨C,he,hc⟩ := Helio.slab_support u hj (fun i => (z i).val)
    (fun i => (z i).property.2) (fun i => (z i).property.1) a
  refine ⟨C,he.symm,hc.weaken ?_⟩
  rw [mul_assoc (8:ℝ) (n:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (sq_nonneg _)

theorem duo (hf : Jade.Input m k α η ξ g P) (hu : Jade.Target P ε u)
    (hj : j ≤ N) (hl : Jade.Active h l ε η)
    {z : Fin n → Ray u N j} (hz : (n:ℝ)*a^2 ≤ b^2)
    (h₀ : Shrink (kernel u) (R₀^2)⁻¹ A) (h₁ : Shrink (slab atom z a) (R₁^2)⁻¹ B)
    (δ : ℝ) :
    score h δ (physicalPacket (√(h:ℝ)*α) g) (A+B) ≤ fee h j l δ ξ b R₀ R₁ := by
  obtain ⟨C,he,hc⟩ := cost_slab hj z hz
  obtain ⟨H,D,hh,hH,he',hd,hm⟩ := NimbusRoot.combined h₀ h₁ he hc (by positivity)
    hu.small (trace_cap z hz)
  rw [hh]
  exact scale_score hf hu hl he' hH hd (by positivity) hm δ

end LogRank.Nimbus
