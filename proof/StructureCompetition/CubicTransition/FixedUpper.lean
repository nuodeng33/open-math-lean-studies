module

public import StructureCompetition.CubicTransition.FixedNormalize

/-!
# Finite upper bound for all three edge roles

The guard ρ>0 excludes only a gap occupying the entire unit interval.
It holds eventually on every sequence with bounded scaled gaps.
-/

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {t ζ x y ρ w : ℝ} {n K u N : ℕ} {d k : ℕ → ℕ} {s : Role}

lemma fixed_sign_le (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hn : 0 < n) (hk : 0 < K)
    (hw : 0 < w) (hu : 0 < u) (p : ℕ) :
    ((p:ℝ)/n) * fixedTerm t ζ (K * w^t) ((K:ℝ)/n * u) ≤
      signCost (fixedHeight t ζ n) t w p u := by
  rw [fixed_signCost ht hζ hn hk hw.le hu]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (fixedTerm_nonneg t hζ (by positivity) (by positivity))

private lemma fixed_max_bound {T : ℝ → Prop} {B : ℝ}
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hw : w = 0 ∨ 0 < w ∧ T w)
    (hf : ∀ z > 0, T z → (K:ℝ)*z^t ≤ B) : (K:ℝ)*w^t ≤ B := by
  rcases hw with rfl|⟨h,h'⟩
  · rwa [Real.zero_rpow (by linarith : t ≠ 0), mul_zero]
  exact hf _ h h'

theorem fixed_cost_upper (ht : 1 ≤ t) (hζ : 0 ≤ ζ) (hd : 0 < d N) (hk : 0 < k N)
    (he : (fixedProblem d k t ζ).Edge N s x y) (hxy : x < y)
    (hr : x+(1-y) = ρ) (hρ : 0 < ρ) (hZ : ρ^(1/t)*ζ < 1) :
    (fixedProblem d k t ζ).cost N s x y ≤
      (k N:ℝ)*(y-x) * fixedH t (ρ^(1/t)*ζ) (x/ρ) / ρ := by
  obtain ⟨hp,hq,hpq,hl,hR,_⟩ := edge_facts hd he hxy
  obtain ⟨hx,_,hy⟩ := (fixedProblem d k t ζ).edge_bounds _ he
  have hb := fixedHeight_nonneg t hζ (d N)
  let p := index (d N) x
  let q := index (d N) y
  let δ := (k N:ℝ)/d N
  have hδ : 0 < δ := by unfold δ; positivity
  have hlen : δ * ((q.val-p.val:ℕ):ℝ) = (k N:ℝ) * (y-x) := by
    rw [fixed_scaled_gap p q hpq]
    unfold p q
    rw [hp,hq]
  have hB : 0 ≤ (k N:ℝ)*(y-x) * fixedH t (ρ^(1/t)*ζ) (x/ρ) / ρ := by
    have hZ' : ρ^(1/t)*ζ ∈ Ico (0:ℝ) 1 := ⟨by positivity, hZ⟩
    have hx' : x/ρ ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg hx hρ.le, (div_le_one hρ).mpr (by linarith)⟩
    exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hxy.le))
      (fixedH_pos ht hZ' hx').le) hρ.le
  have hleft (z : ℝ) (hz : 0 < z) (u : ℕ) (hu : 0 < u) :
      x * fixedTerm t ζ (k N*z^t) (δ*u) ≤ signCost (fixedHeight t ζ (d N)) t z p.val u := by
    exact (congrArg (· * fixedTerm t ζ (k N*z^t) (δ*u)) hp.symm).trans_le
      (fixed_sign_le ht hζ hd hk hz hu p.val)
  have hright (z : ℝ) (hz : 0 < z) (u : ℕ) (hu : 0 < u) :
      (1-y) * fixedTerm t ζ (k N*z^t) (δ*u) ≤
        signCost (fixedHeight t ζ (d N)) t z (d N-q.val) u := by
    have hq' := fixed_mirror_ratio hd q
    rw [show (q.val:ℝ)/d N = y from hq] at hq'
    exact (congrArg (· * fixedTerm t ζ (k N*z^t) (δ*u)) hq'.symm).trans_le
      (fixed_sign_le ht hζ hd hk hz hu _)
  change (k N:ℝ) * (edgeValue (fixedHeight t ζ (d N)) t s p q)^t ≤ _
  unfold edgeValue
  split
  next hs =>
    have hx0 := hl hs
    have hp0 : p.val = 0 := by
      have hh : (p.val:ℝ)/d N = 0 := hp.trans hx0
      exact_mod_cast (div_eq_zero_iff.mp hh).resolve_right (by positivity)
    apply fixed_max_bound (T := fun z => EndTest (d N) (fixedHeight t ζ (d N)) t z (mirror q).val)
      ht hB (endValue_isGreatest ht hb hd (mirror q)).1
    rintro z hz ⟨u, hu, hu', hm⟩
    apply fixed_one_upper ht hζ hρ hZ (.inl hx0) (by positivity) (mul_pos hδ
      (show (0:ℝ) < u by positivity))
    · rw [← hlen]
      simp only [mirror] at hu'
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hδ.le
    · rw [show ρ = 1-y by linarith]
      exact (hright _ hz _ hu).trans hm
  split
  next hs =>
    have hy1 := hR hs
    have hqn : q.val = d N := by
      have hh : (q.val:ℝ)/d N = 1 := hq.trans hy1
      exact_mod_cast (div_eq_one_iff_eq (by positivity : (d N:ℝ) ≠ 0)).mp hh
    apply fixed_max_bound (T := fun z => EndTest (d N) (fixedHeight t ζ (d N)) t z p.val)
      ht hB (endValue_isGreatest ht hb hd p).1
    rintro z hz ⟨u, hu, hu', hm⟩
    apply fixed_one_upper ht hζ hρ hZ (.inr (by linarith)) (by positivity)
      (mul_pos hδ (show (0:ℝ) < u by positivity))
    · rw [← hlen]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hδ.le
    · rw [show ρ = x by linarith]
      exact (hleft _ hz _ hu).trans hm
  apply fixed_max_bound (T := fun z => GapTest (d N) (fixedHeight t ζ (d N)) t z p.val q.val)
    ht hB (gapValue_isGreatest ht hb hd hpq).1
  rintro z hz ⟨u, v, hu, hv, hs, hm⟩
  apply fixed_pair_upper ht hζ hρ hZ hx (sub_nonneg.mpr hy) hr (by positivity)
    (mul_pos hδ (show (0:ℝ) < u by positivity)) (mul_pos hδ (show (0:ℝ) < v by positivity))
  · rw [← hlen, ← mul_add, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hδ.le
  · exact (add_le_add (hleft _ hz _ hu) (hright _ hz _ hv)).trans hm

end StructureCompetition.CubicTransition
