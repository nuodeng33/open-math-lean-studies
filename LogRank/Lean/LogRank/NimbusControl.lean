module

public import LogRank.NimbusDuo
public import LogRank.AdjoinPlus

/-! Absolute and relative control on a single fitted family, including arbitrary Gram contractions. -/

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

structure Joint (K d : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) (P : Op Z h)
    (N j : ℕ) (t b : ℝ) (R₀ R₁ : T → ℝ) (old F : T → Op Z h)
    (z : Fin n → Ray u N j) (a : ℝ) : Prop where
  chosen : Selected u g P α ε N j t (b^2) (ridge R₁) old F z a
  rotation : Helio.Rotation (slab atom z a) (Brook.product Z h)
  relative : ∀ i (w : Key Z h → ℝ), en w ≤ 1 → Arc.G u N j *ᵥ w = w →
    let p := physicalPacket (√(h:ℝ)*α) g
    (b * R₁ i)^2 * response h p (old i + F i) (w - F i *ᵥ w) ≤
      4 * budget T h t * score h t p (old i + F i)
  absolute : ∀ m k η ξ l, Jade.Input m k α η ξ g P → Jade.Active h l ε η →
    ∀ i, let p := physicalPacket (√(h:ℝ)*α) g
         score h t p (old i + F i) ≤ fee h j l t ξ b (R₀ i) (R₁ i) ∧
         ∀ w, en w ≤ 1 → Arc.G u N j *ᵥ w = w →
          (b * R₁ i)^2 * response h p (old i + F i) (w - F i *ᵥ w) ≤
            4 * budget T h t * fee h j l t ξ b (R₀ i) (R₁ i)
  square : ∀ i (I L : Type) [Fintype I] [Fintype L] (H : Matrix (Key Z h) I ℝ)
      (J : Matrix (Key Z h) L ℝ), (old i*(old i)ᵀ-H*Hᵀ).PosSemidef →
        (F i-J*Jᵀ).PosSemidef → ∀ s, 1 ≤ s → s ≤ h →
          α^(2*s) * en (read (fromCols (down Z h * H) (down Z h * J)) (concat g g) s) ≤
            AdjoinPlus.price K d h s ρ ε δ (R₀ i) (R₁ i) (b^2*8) (remainder h j ε b)

def Controls (K d : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) (P : Op Z h) : Prop :=
  ∀ (T : Type) [Fintype T] (R₀ : T → ℝ), (∀ i, 0 < R₀ i) →
    ∃ old : T → Op Z h, Fits (kernel u) (ridge R₀) old ∧
      ∀ (N j : ℕ) (t b : ℝ) (R₁ : T → ℝ), j ≤ N → 0 < t → t ≤ 1 → 0 < b →
      (∀ i, 0 < R₁ i) →
      ∃ (n : ℕ) (z : Fin n → Ray u N j) (a : ℝ) (F : T → Op Z h),
        Joint K d ρ ε δ α g u P N j t b R₀ R₁ old F z a

theorem controls (hu : Jade.Target P ε u)
    (hw : ∀ s, 1 ≤ s → s ≤ h → Fold.Screen K d s ρ ε δ α g u P)
    (hc : Paired K d ρ ε δ α g u P) :
    Controls K d ρ ε δ α g u P := by
  intro T inst R₀ h₀
  obtain ⟨old,ho,hq⟩ := hc T R₀ h₀
  refine ⟨old,ho,?_⟩
  intro N j t b R₁ hj ht ht' hb h₁
  obtain ⟨n,z,a,F,hz,hf,_⟩ := hq N j t b R₁ hj ht ht' hb h₁
  refine ⟨n,z,a,F,hz,?_,hf,?_,?_⟩
  · exact Helio.selected_rotation (z := z) (f := Subtype.val) hu.symm hj
      (fun i => (z i).property.2) a
  · intro m k η ξ l hm hl i p
    have hs := duo hm hu hj hl hz.cap (ho i) (hz.filters i) t
    refine ⟨hs,?_⟩
    intro w hv he
    exact (hf i w hv he).trans (mul_le_mul_of_nonneg_left hs
      (mul_nonneg (by norm_num) (budget_pos T h ht ht').le))
  · intro i I L _ _ H J hH hJ s h₁ h₂
    exact AdjoinPlus.ordered (ho i) (hz.filters i) hH hJ hu (hw s h₁ h₂)
      hz.empty_row hz.trace hz.admissible

end LogRank.Nimbus
