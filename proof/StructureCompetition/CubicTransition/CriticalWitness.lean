module

public import StructureCompetition.CubicTransition.CriticalSplit

/-! Rounded witnesses give the lower edge bound and diverging costs on unbounded gaps. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

variable {d k φ : ℕ → ℕ} {n u v N : ℕ} {s : Role}
variable {t α c a b x y z X G U V S K m w : ℝ}


lemma critical_mass_iff (hK : 0 < K) :
    (x+U/K)*criticalTerm t α c K U + (1-y+V/K)*criticalTerm t α c K V ≤ 1 ↔
      U+V + ((x+U/K)*increment t K (criticalShift t α c U) +
        (1-y+V/K)*increment t K (criticalShift t α c V)) ≤ K*(y-x) := by
  rw [← mul_le_mul_iff_right₀ hK]
  unfold criticalTerm increment
  rw [← sub_nonpos, ← sub_nonpos (b := K*(y-x))]
  apply iff_of_eq
  apply congrArg (fun x : ℝ => x ≤ 0)
  field_simp
  ring

lemma critical_norm_pos {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) (α : ℝ) :
    ∀ᶠ i in atTop, 0 < 1+α/B i := by
  have h := ((tendsto_const_nhds (x := α)).div_atTop hB).const_add 1
  rw [add_zero] at h
  exact h.eventually_const_lt zero_lt_one

lemma critical_increment_limit {B W : ℕ → ℝ} (ht : 1 ≤ t)
    (hB : Tendsto B atTop atTop) (hW : Tendsto W atTop (𝓝 U)) (hU : 0 < U) (α c : ℝ) :
    Tendsto (fun i => increment t (B i) (criticalShift t α c (W i))) atTop
      (𝓝 (t*criticalShift t α c U)) :=
  increment_tendsto ht hB
    (((hW.rpow_const (Or.inl hU.ne')).const_mul (c^(1/t))).const_add α)

variable {x y : ℕ → ℝ}

theorem critical_eventually_above (ht : 1 ≤ t)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) (hφ : StrictMono φ)
    (he : ∀ i, (criticalProblem d k t α).Edge (φ i) s (x i) (y i) ∧ x i < y i)
    (hX : X ∈ Icc (0:ℝ) 1) (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 X))
    (hG : Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop (𝓝 G))
    (hc : 0 < c) (hlt : c < criticalL t α G X) :
    ∀ᶠ i in atTop, c ≤ (criticalProblem d k t α).cost (φ i) s (x i) (y i) := by
  have hG' := ge_of_tendsto' hG fun i => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (he i).2.le)
  obtain ⟨U,V,hU,hV,hs,hm⟩ := critical_spare_split ht hG' hX hc hlt
  obtain ⟨hd',hkp,hk',hδ,hδp⟩ := fixed_sizes hd hk hkd hφ
  obtain ⟨hu,hup⟩ := fixed_round hU hδ hδp
  obtain ⟨hv,hvp⟩ := fixed_round hV hδ hδp
  have hleft := (hx.add (hu.div_atTop hk')).mul (critical_increment_limit ht hk' hu hU α c)
  have hright := ((hy.const_sub 1).add (hv.div_atTop hk')).mul
    (critical_increment_limit ht hk' hv hV α c)
  have hmass := (hu.add hv).add (hleft.add hright)
  rw [add_zero,add_zero] at hmass
  filter_upwards [hd',hkp,critical_norm_pos hk' α,hup,hvp,(hu.add hv).eventually_lt hG hs,
    hmass.eventually_lt hG hm] with i hi hi' hz hp hp' hw hfit
  exact critical_pair_bound ht hz.le hi hi' (he i).1 (he i).2 hc hp hp' rfl rfl hw.le
    ((critical_mass_iff (by positivity)).mpr hfit.le)

lemma symmetric_mass {X Y : ℝ} (hK : 0 < K) (hU : 0 ≤ U) (hx : 0 ≤ X) (hy : Y ≤ 1)
    (h : U+U+max (increment t K (criticalShift t α c U)) 0 ≤ K*(Y-X)) :
    U+U ≤ K*(Y-X) ∧
    (X+U/K)*criticalTerm t α c K U + (1-Y+U/K)*criticalTerm t α c K U ≤ 1 := by
  let D := increment t K (criticalShift t α c U)
  have hs : U+U ≤ K*(Y-X) := (le_add_of_nonneg_right (le_max_right D 0)).trans h
  have hh : X+U/K+(1-Y+U/K) ≤ 1 := by
    have hu := (div_le_iff₀' hK).mpr hs
    rw [add_div] at hu
    linarith
  refine ⟨hs,(critical_mass_iff hK).mpr (le_trans ?_ h)⟩
  rw [← add_mul]
  apply add_le_add_right
  have hnn : 0 ≤ X+U/K+(1-Y+U/K) := by
    have h := sub_nonneg.mpr hy
    positivity
  exact (mul_le_mul_of_nonneg_left (le_max_left D 0) hnn).trans
    (mul_le_of_le_one_left (le_max_right D 0) hh)

theorem critical_long_gap_law (ht : 1 ≤ t) (α : ℝ)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    LongGapLaw (criticalProblem d k t α) := by
  intro s φ hφ x y he hG
  change Tendsto (fun i => (k (φ i):ℝ) * (y i - x i)) atTop atTop at hG
  obtain ⟨hd',hkp,hk',hδ,hδp⟩ := fixed_sizes hd hk hkd hφ
  refine tendsto_atTop.2 fun a => ?_
  let c := max a 0 + 1
  have hc : 0 < c := by unfold c; linarith [le_max_right a 0]
  have hac : a ≤ c := by unfold c; linarith [le_max_left a 0]
  obtain ⟨hu,hup⟩ := fixed_round zero_lt_one hδ hδp
  have hD := critical_increment_limit ht hk' hu zero_lt_one α c
  let B := 1+1+max (t*criticalShift t α c 1) 0
  have hb := (hu.add hu).add (hD.max (tendsto_const_nhds (x := 0)))
  filter_upwards [hd',hkp,critical_norm_pos hk' α,hup,hu.eventually_const_lt zero_lt_one,
    hb.eventually_lt_const (lt_add_one B),hG.eventually_ge_atTop (B+1)]
    with i hi hi' hz hp hpos hfit hg
  obtain ⟨hx,_,hy⟩ := (criticalProblem d k t α).edge_bounds _ (he i).1
  obtain ⟨hs,hm⟩ := symmetric_mass (by positivity : 0 < (k (φ i):ℝ)) hpos.le hx hy
    (hfit.le.trans hg)
  exact hac.trans (critical_pair_bound ht hz.le hi hi' (he i).1 (he i).2 hc hp hp rfl rfl hs hm)

end StructureCompetition.CubicTransition
