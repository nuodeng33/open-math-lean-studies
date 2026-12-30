module

public import LogRank.BrookRatesShow
public import LogRank.BasinRunInverse

/-! Convert the uniform peak inequality back into the physical inverse at the smaller scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Set Real Matrix Jet Compression
open scoped Classical

/-- The peak inequality, stated only in terms of the two boundary observables. -/
abbrev SharpTransfer : Prop :=
  ∀ {Z : Type} [Fintype Z] {k N : ℕ} {f u : Coef Z (k+k)} {L X : ℝ},
    1 ≤ k → central u → DegreeLE f k → (2:ℝ)^6400 ≤ L →
    ((k+k:ℕ):ℝ) ≤ L^2048 → 0 < X →
    let T := bandTime (N+1)
    let w := fun t i => W T (band u N i) t
    let σ := fun t i => V (band u N i) t
    let M := changeProduct (Q u)
    let r := √((k+k:ℕ):ℝ)*L
    let D := letterWord (Q u)
    let F := fun t => showAt (k+k) (pair₁ f) (r • tint (σ t) (chart M (k+k) (w t) D)) 1
    let O := fun t => showAt (k+k) (pair₁ (concat f f))
      (r • tint (σ t) (chart M (k+k) (w t) D)) 1
    (∀ t ∈ Icc 0 T, q t * sqMean (k+k) (O t) ≤ X) →
      ∀ t ∈ Icc 0 T, q t * sqMean (k+k) (F t * F t) ≤ 4*X

private theorem sharp_flow_price {ξ : ℝ} {d : ℕ} (hd : 1 ≤ d)
    (hx : 0 < ξ) : (2:ℝ)^(52*d)*(4*(2^(31*d)*ξ)) ≤ (2:ℝ)^(85*d)*ξ := by
  rw [← mul_assoc 4,← mul_assoc,show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add]
  apply mul_le_mul_of_nonneg_right _ hx.le
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem sharp_inverse (h : SharpTransfer) : Grade.BasinCap.Inverse := by
  intro Z _ d k f u η ξ P L hl hl' hd hf hu hc hz hk hkd he hp hr hp₀ ha hw hx hb
  subst d
  have hl₁ : 1 ≤ L := (one_le_pow₀ (by norm_num)).trans hl
  apply le_trans _ (sharp_flow_price hd hx)
  apply weighted_recover_show hd hl₁ hf hu hc hz he (by positivity)
  intro N hn t ht₀ ht
  apply h (N := N) (by omega) hc hk hl hl' (by positivity) _ t ⟨ht₀,ht⟩
  intro s hs
  exact weighted_show hd hl₁ hs.1 hs.2 hn hu hc hz he hp hr hp₀ ha hw hx hb

end LogRank.Square.Fast.Brook
