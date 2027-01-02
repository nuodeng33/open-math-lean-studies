module

public import LogRank.VirgaPrices

/-! All real observation times, both estimates on unresolved marks, and recovery of the original pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Virga

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u g : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j}

structure Run (K d : ℕ) (ρ ε δ α : ℝ) (g u : Coef Z h) (P : Op Z h)
    (N₀ j : ℕ) (e b κ₀ κ₁ : ℝ) (times : T → ℝ) (old F : T → Op Z h)
    (z : Fin n → Ray u N₀ j) (a : ℝ) : Prop where
  select : Nimbus.Joint K d ρ ε δ α g u P N₀ j e b
    (radii 1 κ₀ times) (radii 2 κ₁ times) old F z a
  observe : ∀ N t, t ≤ bandTime (N+1) → Iris.tail N t ≤ 1 →
    sqMean h (path (slab atom z a) κ₀ κ₁ N u t α (concat g g)) ≤
      observer K d h j N ρ ε δ b κ₀ κ₁ t
  residual : ∀ N t, t ≤ bandTime (N+1) → Iris.tail N t ≤ 1 → ∀ i, t ≤ times i →
    ∀ x, en x ≤ 1 → Arc.G u N₀ j *ᵥ x = x →
    let B := slab atom z a
    marker B κ₀ κ₁ N u g α t (x-F i *ᵥ x) ≤
      markerCap T h N t e b κ₁ (times i) (rel B κ₀ κ₁ N u g α e (times i))
  optimize : ∀ m k η ξ l, Jade.Input m k α η ξ g P → Jade.Active h l ε η →
    ∀ N t, t ≤ bandTime (N+1) → Iris.tail N t ≤ 1 → ∀ i, t ≤ times i →
    ∀ x, en x ≤ 1 → Arc.G u N₀ j *ᵥ x = x →
    let B := slab atom z a
    marker B κ₀ κ₁ N u g α t (x-F i *ᵥ x) ≤
      markerCap T h N t e b κ₁ (times i) (min (rel B κ₀ κ₁ N u g α e (times i))
        (cash h j l e ξ b κ₀ κ₁ (times i)))
  recover : ∀ N m j, 1 ≤ h → 1 ≤ (16:ℝ)^m * κ₀ → j+m ≤ N →
    ∀ X : ℝ, 0 ≤ X → (∀ i ≤ j,
      sqMean h (path (slab atom z a) κ₀ κ₁ N u (bandTime (i+m)) α g) ≤
        ((16:ℝ)^(i+m) * X)^2) →
      |g ⬝ᵥ u| ≤ (16^j:ℝ)⁻¹ + (16*j + 4^h) * 2^(6*h+1) * (16^m * X)

def Available (K d : ℕ) (ρ ε δ α : ℝ) (g u : Coef Z h) (P : Op Z h) : Prop :=
  ∀ (T : Type) [Fintype T] (times : T → ℝ) (κ₀ : ℝ), 0 < κ₀ →
    κ₀^2 * Angle.mass (kernel u) ≤ 1 →
    ∃ old : T → Op Z h, Fits (kernel u) (ridge (radii 1 κ₀ times)) old ∧
      ∀ (N₀ j : ℕ) (e b κ₁ : ℝ), j ≤ N₀ → 0 < e → e ≤ 1 → 0 < b →
        0 < κ₁ → κ₁^2 * (b^2*8) ≤ 1 →
      ∃ (n : ℕ) (z : Fin n → Ray u N₀ j) (a : ℝ) (F : T → Op Z h),
        Run K d ρ ε δ α g u P N₀ j e b κ₀ κ₁ times old F z a

theorem available (hu : Jade.Target P ε u)
    (hw : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P)
    (hg : g (Jet.empty Z h) = 0) (hg' : en g ≤ 1)
    (hcap : en (dilate ((h:ℝ)*α) g) ≤ 1) (hl : 1 ≤ α)
    (hc : Nimbus.Controls K d ρ ε δ α g u P) : Available K d ρ ε δ α g u P := by
  intro T _ times κ₀ h₀ hm
  obtain ⟨old,ho,hs⟩ := hc T (radii 1 κ₀ times) (fun _ => amp_pos _ h₀ _)
  refine ⟨old,ho,?_⟩
  intro N₀ j e b κ₁ hj hx he hb h₁ hn
  obtain ⟨n,z,a,F,hz⟩ := hs N₀ j e b (radii 2 κ₁ times) hj hx he hb (fun _ => amp_pos _ h₁ _)
  have hr : (√(h:ℝ)*α)^2 = h*α^2 := by rw [mul_pow,sq_sqrt (by positivity)]
  refine ⟨n,z,a,F,hz,fun _ _ ht he' =>
    continuous_square hu hj hw hz.chosen hg hcap hl h₀ h₁ ht he',?_,?_,?_⟩
  · intro N t ht he' i hi x x₀ x₁
    have hB : κ₁^2 * Angle.mass (slab atom z a) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hz.chosen.trace (sq_nonneg _)).trans hn
    exact priced hz.chosen ho hb hx he hcap hl h₀ h₁ ht he' i hi
      (clock_score (A := kernel u) (B := slab atom z a) (s := times i) (ho i)
        (hz.chosen.filters i) h₀ h₁ hm hB hg hr hl N e) x x₀ x₁
  · exact fun _ _ _ _ _ hi₀ ha _ _ ht ht' =>
      priced_min hz ho hb hx he hg hi₀ ha h₀ h₁ hm hn ht ht'
  · intro N m j hd ha hn X hX hF
    exact Iris.recovery (B := slab atom z a) (κ₁ := κ₁) hg' hu.small hu.symm hd hg ha h₀ hn
      hr hl hX hF

end LogRank.Virga
