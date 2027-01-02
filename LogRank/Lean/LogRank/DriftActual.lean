module

public import LogRank.DriftFit

/-! All sign labels at a retained anchor share their population and alphabet. The prescribed directions have no list-rank constraint. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

open WeightToll (bill)
variable {T : X → Finset Y} {g : X → Y → Bool}
    {K m n q e p l a : ℕ} {f : X → Y → Key Z d → ℝ}
    {F : X → Y → Matrix (Key Z d) H ℝ}

theorem actual (h : ReachCut.Ready q e n K p) (hr : r^2+r ≤ K^p)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hB : 2 ≤ B) (hb : 2 ≤ b)
    (hz : Width B c w z) (hwid : (r^2+r+1)^2*K^16001 ≤ B^l)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hD : γ ≤ D)
    (j : ℕ) (hm : 10 ≤ m) (hk : 2*k ≤ d)
    (ht : ∀ x, (T x).Nonempty) (hrank : ∀ x, listRank (f x) ≤ r)
    (hf : ∀ x y, Normalized g z T b m k x y (f x y) ∧ Low w G (f x y))
    (hF : ∀ x y, Angle.mass (F x y) ≤ 1) :
    Recorded g z w T b m k G f F β D K j c l B := by
  have hpol : Pass w (2*G) z T (smallTests f g b m) F β (scale q n) D
      ((K:ℝ)^1000)⁻¹ (responseBound K) (reserve K) l j c B b := by
    refine passes (ready h hr) (hw.mono (by omega)) (by omega) hB hb hz hwid
      hγ hβ hD j (test_rank hrank) ht ?_ hF ?_
    · intro x y
      exact testColumn_mass (hf x y).1.energy
        ((correction_small g hb hm x y).trans (p_small hb))
    intro x y
    exact quadratic_of_degree hk (hf x y).2 (hf x y).1
  obtain ⟨V,inst,u,z',φ,U,T',hT,hU,hW,he,hframe,htest⟩ := hpol
  refine ⟨V,inst,u,z',φ,U,T',hT,hU,hW,?_,hframe,?_⟩
  · intro x
    apply (he x).trans
    rw [mul_pow (b:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h.scale (sq_nonneg _)) (Nat.cast_nonneg _)))
      (pow_nonneg (sq_nonneg _) _)
  intro x y hy
  have hx : 1 ≤ D := hγ.trans hD
  refine ⟨transport hx φ (hf x y).1 ((hT x).1 hy),?_⟩
  unfold smallTests at htest
  exact htest.monitored hx h.pos (by unfold ReachCut.loss; positivity)
    h.response x y hy

end LogRank.Drift
