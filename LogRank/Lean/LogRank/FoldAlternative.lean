module

public import LogRank.FoldProfile

/-! Take the least-norm direction in the witnessing alphabet and use it for the actual square reads. -/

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

def admissible (G W h n : ℕ) (a : ℕ → ℝ) (ε : ℝ) :=
  ∀ (V : Type) (u : V → ℕ), RangeOK u G → Scaled (a ∘ u) u W h n ε

theorem Progress.profile (h : 2*k ≤ d) (hd : d ≤ n) (hD : d+d ≤ n) (hk : 1 ≤ k)
    (hW : G ≤ W) (ha : ∀ i, 1 ≤ a₀ i) (hc : 1 ≤ α)
    (hl : 2*(k:ℝ) ≤ D) (ht : (2*(k:ℝ)/D)^k ≤ δ) (hθ : |θ| ≤ δ)
    (hf : en f ≤ 1) (hz : f (empty Z d) = 0) (hlo : Low w G f)
    (hβ : 1 ≤ β) (hρ : 0 ≤ ρ)
    (hr : admissible G W (2*k) n a₀ ε)
    {e : Z ↪ V} (he : ∀ a, u (e a) = w a) (hu : RangeOK u G)
    (hp : Progress (optic h (h.trans hd) W ha hc) (2*W) (fun a => a₀ a * (α*D))
      u G z' x e (source n w a₀ α (signal (2*k) β D f)) (signal (2*k) β D f)
      θ D K (2*k) ρ t) :
    let v := fit (2*W) (fun a => a₀ a * (α*D)) u z' x e (source n w a₀ α (signal (2*k) β D f))
    size v ≤ ρ^t ∨ Profile K d k ρ ε δ α (size v) := by
  intro v
  have hD' : 1 ≤ D := by
    have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
    linarith only [hl,h₁]
  have hb := one_le_pow₀ (n := 2*k) hβ
  rcases hp with hg|hg
  · have hs : en (signal (2*k) β D f) ≤ 1 :=
      (damp_contractive Z d hD' _).trans ((damp_contractive Z d hb _).trans hf)
    exact Or.inl (hg.trans (mul_le_of_le_one_right (pow_nonneg hρ _)
      (source_size_le hd ha hc w hs)))
  obtain ⟨I,inst,s,r,g,i,hi,_,hgi,hle,_,htest⟩ := hg
  have hg (l) : s (g l) = w l := (hi _).symm.trans (by rw [← hgi] at he; exact he l)
  have h₀ : en (raw g β (2*k) f) ≤ 1 := by
    rw [raw,inject_en]
    exact (damp_contractive Z d hb _).trans hf
  have h₁ : raw g β (2*k) f (empty I d) = 0 := by
    rw [raw,inject_empty,damp_empty,hz]
  have hw : RangeOK s G := fun a => by rw [← hi]; exact hu _
  have hlow : Low s W (raw g β (2*k) f) := raw_low hg (hlo.mono hW)
  have hx := approximate h hd hk hl ht ha hc g hg h₀ hlow r x
  rw [signal_raw] at htest
  apply Or.inr
  exact present h hd hD hk hW ha hc hl ht hθ h₀ h₁ (hr I s hw)
    (ray_mem _ _ _ _ _ _ _ _ _) (ray_le _) htest
    (hle.trans (sub_le_iff_le_add'.mp (abs_le.mp hx).2))

end LogRank.Fold
