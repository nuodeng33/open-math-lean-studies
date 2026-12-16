import ParityHistSandwich
/-! C.8: each *specified* ideal prefix is charged at most the product
of its one-pair costs. No estimate here counts possible suffix words. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal
variable {C κ : ℝ}

theorem inv_det_mul (B H : Endo) :
    |(B.comp H).det|⁻¹ = |B.det|⁻¹ * |H.det|⁻¹ := by
  rw [det_mul,abs_mul,mul_inv]

theorem prefix_cost (L : Local D) (G : Cone D)
    {b : ℝ} (hb : 0 ≤ b)
    (hj : ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (e : EndData D 0 s y) (h : path D w 0 s y z) (j : Fin (n+1)) :
    ∃ V : Endo, carries D w 0 (z 0).2 j 0 V ∧ |V.det|⁻¹ ≤ b^j.val := by
  induction j using Fin.induction with
  | zero =>
    refine ⟨.id ℝ Base,carries_zero ..,?_⟩
    simp only [det_refl, abs_one, inv_one,Fin.val_zero,pow_zero,le_refl]
  | succ i hi =>
    obtain ⟨V,hv,hi⟩ := hi
    obtain ⟨hz,hs⟩ := path_zero L e h i.castSucc
    refine ⟨_,carries_next h hv (G.diff (w i) _ (h.1 i.castSucc))
      (G.flat _ _ (h.1 i.castSucc) hz),?_⟩
    rw [inv_det_mul,Fin.val_succ,pow_succ,mul_comm]
    exact mul_le_mul hi (hj _ _ (h.1 i.castSucc) hz hs) (by positivity) (pow_nonneg hb _)

theorem density_zero_bound (L : Local D) (hk : 0 ≤ D.k) (G : Cone D)
    {b : ℝ} (hb : 0 ≤ b)
    (hj : ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = s →
      |(base (G.P a v) 0).det|⁻¹ ≤ b)
    (e : EndData D 0 s y) (w : Fin n → ι) :
    density D w 0 (s,y) ≤ b^n := by
  obtain ⟨V,hv,hi⟩ := prefix_cost L G hb hj e (pre_path L hk e w) (Fin.last n)
  have hh : fderiv ℝ (term D w 0) (pre D w 0 (s,y)) = V := (carries_base hv).fderiv
  change |(fderiv ℝ (term D w 0) (pre D w 0 (s,y))).det|⁻¹ ≤ b^n
  rw [hh]
  exact hi

theorem push_prefix (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (G : Cone D) {E U : Set Base} (hm : MeasurableSet E) (he : E ⊆ clean D w 0)
    (hu : term D w 0 '' E ⊆ U)
    {b : ℝ} (hb : 0 ≤ b)
    (hj : ∀ u ∈ U, ∀ a v, v ∈ slab D → v.1 = 0 → v.2.1 = u.1 →
      |(base (G.P a v) 0).det|⁻¹ ≤ b) :
    volume E ≤ ENNReal.ofReal (b^n) * volume U := by
  rw [volume_as_weight L hk c G hm he, ← setLIntegral_const]
  refine le_trans ?_ (lintegral_mono_set hu)
  apply setLIntegral_mono' (term_measurable L hk c G hm he)
  rintro ⟨s,y⟩ h
  have h0 : EndData D 0 s y := (bij_term L hk w 0).mapsTo.image_subset (image_mono he h)
  exact ENNReal.ofReal_le_ofReal (density_zero_bound L hk G hb (hj _ (hu h)) h0 w)

end MAIS.CoinLine.Parity.History

