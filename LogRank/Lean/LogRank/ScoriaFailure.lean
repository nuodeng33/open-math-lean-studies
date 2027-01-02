module

public import LogRank.ScoriaForce

/-! Failure of a single fit bound forces failure at every time split on the same field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

variable {J : ℝ} {u f : Coef Z (k+k)} {P : Op Z (k+k)}
    {old F : T → Op Z (k+k)} {z : Fin n → Ray u N₀ j}

structure Failure (u : Coef Z (k+k)) (B : Matrix (Key Z (k+k)) I ℝ)
    (κ₀ κ₁ α : ℝ) (N : ℕ) (f : Coef Z (k+k)) (J c t : ℝ) : Prop where
  early : t < 3/2*J
  large : Excess u B κ₀ κ₁ α N f (Marble.φ J) c t (threshold J)
  witness : ∀ q ν : ℝ, 0 < ν → t ≤ q → q ≤ bandTime (N+1) →
    ¬ Controlled u B κ₀ κ₁ α N f c t q ν

def Obstructed (K d : ℕ) (ρ ε δ α L : ℝ) (f u : Coef Z (k+k)) (P : Op Z (k+k)) : Prop :=
  ∀ (T : Type) [Fintype T] (times : T → ℝ) (κ₀ : ℝ), 0 < κ₀ →
    κ₀^2 * Angle.mass (kernel u) ≤ 1 →
    ∃ old : T → Op Z (k+k), Fits (kernel u) (ridge (Virga.radii 1 κ₀ times)) old ∧
      ∀ (N₀ j : ℕ) (e b κ₁ : ℝ), j ≤ N₀ → 0 < e → e ≤ 1 → 0 < b →
        0 < κ₁ → κ₁^2 * (b^2*8) ≤ 1 →
      ∃ (n : ℕ) (z : Fin n → Ray u N₀ j) (a : ℝ) (F : T → Op Z (k+k)),
        Virga.Run K d ρ ε δ α f u P N₀ j e b κ₀ κ₁ times old F z a ∧
        ∀ m N l p J c η, Window K d (k+k) j N J ρ ε δ b κ₀ κ₁ →
          Scale (k+k) m α c η → η ≤ 1/1000 →
          1 ≤ (16:ℝ)^l * κ₀ → p+l ≤ N → charge (k+k) l p (threshold J) + δ < L →
          ∃ t, Failure u (slab atom z a) κ₀ κ₁ α N f J c t

theorem obstruction {L : ℝ} (hf : DegreeLE f k)
    (hz : f (Jet.empty Z (k+k)) = 0) (hg : en (dilate (((k+k:ℕ):ℝ)*α) f) ≤ 1)
    (hx : central u) (hL : L ≤ f ⬝ᵥ u + δ)
    (h : Virga.Available K d ρ ε δ α f u P) : Obstructed K d ρ ε δ α L f u P := by
  intro T _ times κ₀ h₀ hm
  obtain ⟨old,ho,hs⟩ := h T times κ₀ h₀ hm
  refine ⟨old,ho,?_⟩
  intro N₀ j e b κ₁ hj ha he hb h₁ hn
  obtain ⟨n,z,a,F,hr⟩ := hs N₀ j e b κ₁ hj ha he hb h₁ hn
  refine ⟨n,z,a,F,hr,?_⟩
  intro m N l p J c η hw hscale hη hl hp hv
  have hy := lt_of_add_lt_add_right (hv.trans_le hL)
  obtain ⟨t,ht,hv'⟩ := force hw hr hscale hη hf rfl hz hg hx hm hn hl hp
    (hy.trans_le (le_abs_self _))
  exact ⟨t,ht,hv',fun _ _ hν ht' hq => hv'.fails hf hscale.pos hscale.base hν ht' hq⟩

end LogRank.Scoria
