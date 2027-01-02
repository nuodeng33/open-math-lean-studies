module

public import LogRank.FoldBand

/-! The same minimum that generated the direction is read back by one pairing up to the high-degree tail. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


open Drift (coefficient regularizer)
open Square.Fast
open Square.Fast.DoubleMark (boost boost_short boost_mass boost_energy)
variable {ρ δ ε θ α R t₀ η : ℝ} {a₀ : ℕ → ℝ} {f : Key Z d → ℝ} {v : Key Z n → ℝ}
    {s : ℕ} {H₀ B₀ : Op Z h}

open Grade.DoubleMark (lowBand_scale squeeze_empty)
open Grade.TraceCap (Scaled missed central_low)
open Grade.BasinCap (band_damping)

theorem tail_pair (h : 2*k ≤ d) (hd : d ≤ n) (hk : 1 ≤ k)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ)
    (hc : 1 ≤ α) (hf : en f ≤ 1) (hw : Low w W f) (hv : en v ≤ 1) :
    |(damp Z d (α*D) *ᵥ f) ⬝ᵥ truncate hd v -
      shortInput h f α D ⬝ᵥ truncate (h.trans hd) (low w W v)| ≤ δ := by
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hl
  have hδ : 0 ≤ δ := le_trans (by positivity) ht
  let p := damp Z d (α*D) *ᵥ f
  have hr : Low w W (lowBand k p) := by
    intro a ha
    simp only [lowBand,Pi.sub_apply,above,p,damp_apply,hw a ha,mul_zero]
    split <;> simp
  have he : shortInput h f α D ⬝ᵥ truncate (h.trans hd) (low w W v) =
      lowBand k p ⬝ᵥ truncate hd v := by
    rw [TraceCap.low_left hr hd]
    have hx : DegreeLE (lowBand k p) (2*k) := fun a ha => lowBand_degree k p a (by omega)
    exact truncate_dot h hx (truncate hd (low w W v))
  obtain ⟨h₁,h₂⟩ := BasinCap.scale_bounds hk hc hl ht
  rw [he,← sub_dotProduct]
  have h₃ : p - lowBand k p = above k p := by rw [lowBand,sub_sub_cancel]
  change |(p-lowBand k p) ⬝ᵥ _| ≤ _
  rw [h₃]
  apply le_of_sq_le_sq _ hδ
  rw [sq_abs]
  exact (Angle.cs _ _).trans ((mul_le_of_le_one_right (en_nn _)
    ((truncate_en _ _).trans hv)).trans (damp_tail_one hf hk h₁ h₂))

theorem approximate (h : 2*k ≤ d) (hd : d ≤ n) (hk : 1 ≤ k)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ)
    (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (e : Z ↪ V) (hw : ∀ i, u (e i) = w i)
    (hf : en (raw e β j f) ≤ 1) (hu : Low u W (raw e β j f))
    (z' : X → V → ℝ) (x : X) :
    let v := fit (2*W) (fun a => a₀ a * (α*D)) u z' x e
      (source n w a₀ α (signal j β D f))
    |size v - shortInput h (raw e β j f) α D ⬝ᵥ core (h.trans hd) u W a₀ (ray v)| ≤ δ := by
  intro v
  have he := fit_pairing hd e hw (2*W) a₀ α D z' x (signal j β D f)
  change size v = _ at he
  rw [he,signal_raw,mulVec_mulVec,← Drift.damp_product]
  exact tail_pair h hd hk hl ht hc hf hu ((attenuate_en
    (show ∀ i, 1 ≤ (a₀ ∘ u) i from fun i => ha (u i)) _).trans (ray_le _))

end LogRank.Fold
