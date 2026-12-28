module

public import StructureCompetition.CubicTransition.CriticalNecessary

/-! The genuine finite upper bound for every edge role, with no division by a vanishing weight. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {d k φ : ℕ → ℕ} {n u v N : ℕ} {s : Role}
variable {t α c a b x y z X G U V S K m w : ℝ}


private lemma critical_max_bound {T : ℝ → Prop} {B : ℝ}
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hw : w = 0 ∨ 0 < w ∧ T w)
    (hf : ∀ z > 0, T z → K^(t+1)*z^t*m ≤ B) : K^(t+1)*w^t*m ≤ B := by
  rcases hw with rfl|⟨h,h'⟩
  · rwa [Real.zero_rpow (by linarith : t ≠ 0), mul_zero,zero_mul]
  exact hf _ h h'

theorem critical_cost_upper (ht : 1 ≤ t) (hζ : 0 ≤ 1+α/(k N:ℝ))
    (hd : 0 < d N) (hk : 0 < k N)
    (he : (criticalProblem d k t α).Edge N s x y) (hxy : x < y) :
    (criticalProblem d k t α).cost N s x y *
        (x^criticalR t + (1-y)^criticalR t)^(t+1) ≤
      costBranch t α (enlargedGap t α (k N) ((k N:ℝ)*(y-x))) := by
  obtain ⟨hp,hq,hpq,hl,hR,_⟩ := edge_facts hd he hxy
  obtain ⟨hx,_,hy⟩ := (criticalProblem d k t α).edge_bounds _ he
  have hb := fixedHeight_nonneg t hζ (d N)
  let p := index (d N) x
  let q := index (d N) y
  let δ := (k N:ℝ)/d N
  let K := (k N:ℝ)
  let G := K*(y-x)
  have hK : 0 < K := by unfold K; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hG : 0 ≤ G := (mul_pos hK (sub_pos.mpr hxy)).le
  have hB := costBranch_nonneg ht α (hG.trans (enlargedGap_ge t α hK hG))
  have hlen : δ * ((q.val-p.val:ℕ):ℝ) = G := by
    rw [fixed_scaled_gap p q hpq]
    unfold p q G K
    rw [hp,hq]
  have heq : x+(1-y) = 1-G/K := by
    rw [show G = K*(y-x) from rfl,mul_div_cancel_left₀ _ hK.ne']
    ring
  have hpos (u : ℕ) (hu : 0 < u) : 0 < δ*u := by positivity
  have hleft (z : ℝ) (hz : 0 < z) (u : ℕ) (hu : 0 < u) :
      signCost (fixedHeight t (1+α/K) (d N)) t z p.val u =
        (x+δ*u/K)*criticalTerm t α (K^(t+1)*z^t) K (δ*u) := by
    rw [fixed_signCost ht hζ hd hk hz.le hu, criticalTerm_at_w ht hK hz (hpos _ hu)]
    unfold p
    rw [hp]
  have hright (z : ℝ) (hz : 0 < z) (u : ℕ) (hu : 0 < u) :
      signCost (fixedHeight t (1+α/K) (d N)) t z (d N-q.val) u =
        (1-y+δ*u/K)*criticalTerm t α (K^(t+1)*z^t) K (δ*u) := by
    rw [fixed_signCost ht hζ hd hk hz.le hu, fixed_mirror_ratio hd q,
      criticalTerm_at_w ht hK hz (hpos _ hu)]
    unfold q
    rw [hq]
  change K^(t+1) * (edgeValue (criticalHeight t α (d N) (k N)) t s p q)^t * _ ≤ _
  rw [critical_height_eq]
  unfold edgeValue
  split
  next hs =>
    have hx0 := hl hs
    have hp0 : p.val = 0 := by
      have hh : (p.val:ℝ)/d N = 0 := hp.trans hx0
      exact_mod_cast (div_eq_zero_iff.mp hh).resolve_right (by positivity)
    apply critical_max_bound
      (T := fun z => EndTest (d N) (fixedHeight t (1+α/K) (d N)) t z (mirror q).val)
      ht hB (endValue_isGreatest ht hb hd (mirror q)).1
    rintro z hz ⟨u, hu, hu', hm⟩
    rw [show x^criticalR t = 0 by rw [hx0,Real.zero_rpow (criticalR_bounds ht).1.ne'],zero_add]
    apply critical_one_upper ht hK hζ (by positivity) (sub_nonneg.mpr hy) (hpos u hu)
    · rw [← hlen]
      simp only [mirror] at hu'
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hδ.le
    · linarith only [heq,hx0]
    · rwa [← hright _ hz _ hu]
  split
  next hs =>
    have hy1 := hR hs
    have hqn : q.val = d N := by
      have hh : (q.val:ℝ)/d N = 1 := hq.trans hy1
      exact_mod_cast (div_eq_one_iff_eq (by positivity : (d N:ℝ) ≠ 0)).mp hh
    apply critical_max_bound
      (T := fun z => EndTest (d N) (fixedHeight t (1+α/K) (d N)) t z p.val)
      ht hB (endValue_isGreatest ht hb hd p).1
    rintro z hz ⟨u, hu, hu', hm⟩
    rw [show (1-y)^criticalR t = 0 by rw [hy1,sub_self,Real.zero_rpow (criticalR_bounds ht).1.ne'],add_zero]
    apply critical_one_upper ht hK hζ (by positivity) hx (hpos u hu)
    · rw [← hlen]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hδ.le
    · linarith only [heq,hy1]
    · rwa [← hleft _ hz _ hu]
  apply critical_max_bound
    (T := fun z => GapTest (d N) (fixedHeight t (1+α/K) (d N)) t z p.val q.val)
    ht hB (gapValue_isGreatest ht hb hd hpq).1
  rintro z hz ⟨u, v, hu, hv, hs, hm⟩
  apply critical_pair_upper ht hK hζ (by positivity) hx (sub_nonneg.mpr hy)
    (hpos _ hu) (hpos _ hv) _ heq
  · rwa [← hleft _ hz _ hu,← hright _ hz _ hv]
  · rw [← hlen,← mul_add,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) hδ.le

end StructureCompetition.CubicTransition
