module

public import LogRank.MicaBudget

/-! A fixed finite family of Hankel matrices controls every residual first derivative in a prescribed spectral prefix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

structure Selected (u g : Key Z h → ℝ) (P : Op Z h) (α ε : ℝ) (N j : ℕ)
    (ξ R : ℝ) (τ : T → ℝ) (old F : T → Op Z h) (z : Fin n → Ray u N j) (a : ℝ) : Prop where
  cap : (n:ℝ)*a^2 ≤ R
  trace : Angle.mass (slab atom z a) ≤ R*8
  empty_row : ∀ i, slab atom z a (empty Z h) i = 0
  defect : Cost (down Z h * slab atom z a - P * (down Z h * slab atom z a))
      (R * ((weightOf h j ε)^2*((4:ℝ)^h)^2))
  filters : Fits (slab atom z a) τ F
  response : Resolves (physicalPacket (√(h:ℝ)*α) g)
    (fun w : Ray u N j => w.val) h ξ R (budget T h ξ) τ old F

theorem select (ht : Jade.Target P ε u) (hf : en (dilate ((h:ℝ)*α) g) ≤ 1)
    (ha : 1 ≤ α) (hj : j ≤ N)
    (hx : 0 < ξ) (he : ξ ≤ 1) (hr : 0 ≤ R) (hτ : ∀ i, 0 < τ i) (ho : Fixed old) :
    ∃ (n : ℕ) (z : Fin n → Ray u N j) (a : ℝ) (F : T → Op Z h),
      Selected u g P α ε N j ξ R τ old F z a := by
  obtain ⟨n,z,a,F,hc,hf',hw⟩ := choose_mass hx ho (detects u hj) hτ hr
    (budget_pos T h hx he) (budget_room T hf ha hx he)
  exact ⟨n,z,a,F,hc,trace_cap z hc,slab_empty z a,
    legal_slab ht hj (automatic _ _ _) z hr hc,hf',hw⟩

theorem Selected.unresolved {z : Fin n → Ray u N j}
    (hx : Selected u g P α ε N j ξ R τ old F z a) (i : T)
    (w : Key Z h → ℝ) (hw : en w ≤ 1) (he : Arc.G u N j *ᵥ w = w) :
    let p := physicalPacket (√(h:ℝ)*α) g
    R * Mica.response h p (old i + F i) (w - F i *ᵥ w) ≤
      4 * budget T h ξ * τ i * score h ξ p (old i + F i) :=
  hx.response i ⟨w,hw,he⟩

end LogRank.Mica
