module

public import StructureCompetition.CubicTransition.PathValue
public import StructureCompetition.CubicTransition.FixedLaw

/-! The original matrix errors and empirical cut distributions. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t α c : ℝ}
variable {d k : ℕ → ℕ} {height scale : ℕ → ℝ} {M : Menu} {P : CutPath n}

variable {F : ℝ → ℝ} {ζ : ℝ}

/-- Saturation and uniform empirical convergence for every sequence of
asymptotically optimal cut menus. Initial empty menus are immaterial. -/
def CutLimit (d k : ℕ → ℕ) (height scale : ℕ → ℝ) (t c : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ T : (N : ℕ) → Finset (Fin (d N+1)),
    (∀ᶠ N in atTop, (T N).Nonempty ∧ (T N).card ≤ k N) →
    Tendsto (fun N => scale N * (menuValue (height N) t (T N)) ^ t) atTop (𝓝 c) →
    Tendsto (fun N => ((T N).card:ℝ)/k N) atTop (𝓝 1) ∧
    TendstoUniformly (fun N => cutCDF (T N)) F atTop

theorem transfer_cuts (ht : 1 ≤ t) (hd : ∀ᶠ N in atTop, 0 < d N)
    (hb : ∀ᶠ N in atTop, 0 ≤ height N) (hs : ∀ᶠ N in atTop, 0 ≤ scale N)
    (hlim : ∀ M : ℕ → Menu,
      (∀ᶠ N in atTop, (edgeProblem d k height scale t).Valid N (M N)) →
      Tendsto (fun N => (edgeProblem d k height scale t).value N (M N)) atTop (𝓝 c) →
      Tendsto (fun N => ((M N).r:ℝ)/k N) atTop (𝓝 1) ∧
      TendstoUniformly (fun N => (M N).empirical) F atTop) :
    CutLimit d k height scale t c F := by
  classical
  intro T hT hv
  let M := fun N => if hn : 0 < d N then
    if ht' : (T N).Nonempty then gridMenu hn (CutPath.ofMenu _ ht') else emptyMenu
    else emptyMenu
  let A := edgeProblem d k height scale t
  have he : ∀ᶠ N in atTop, A.Valid N (M N) ∧
      scale N * (menuValue (height N) t (T N)) ^ t = A.value N (M N) ∧
      (M N).r = (T N).card ∧ (M N).empirical = cutCDF (T N) := by
    filter_upwards [hd,hb,hs,hT] with N hn hb' hs' h
    dsimp only [M]
    rw [dite_eq_left hn,dite_eq_left h.1]
    let Q := CutPath.ofMenu (T N) h.1
    have hu : Q.menu = T N := CutPath.ofMenu_menu _ _
    have he := value_eq (k := k) ht hb' hs' hn (gridMenu_tracks hn Q)
    have hf := empirical_eq (gridMenu_tracks hn Q)
    rw [hu] at he hf
    exact ⟨gridMenu_valid hn h.2,he.symm,rfl,hf⟩
  obtain ⟨hc,hf⟩ := hlim M (he.mono fun _ h => h.1)
    (hv.congr' (he.mono fun _ h => h.2.1))
  constructor
  · refine hc.congr' ?_
    filter_upwards [he] with N h
    rw [h.2.2.1]
  · refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [he,Metric.tendstoUniformly_iff.mp hf ε hε] with N h hi x
    rw [← h.2.2.2]
    exact hi x

/-- The error condition can be imposed directly on the selected
closed matrix sets, with the same real or complex scalar field. -/
theorem CutLimit.of_menuErr (hl : CutLimit d k height scale t c F)
    (ht : 1 ≤ t) (hd : ∀ᶠ N in atTop, 0 < d N) (hb : ∀ᶠ N in atTop, 0 ≤ height N)
    {K : (N : ℕ) → Set (Schatten 𝕜 (d N) ht)}
    (hK : ∀ᶠ N in atTop, IsCompact (K N) ∧ Metric.sphere 0 1 ⊆ K N ∧
      K N ⊆ Metric.closedBall 0 1)
    (T : (N : ℕ) → Finset (Fin (d N+1))) (hne : ∀ N, (T N).Nonempty)
    (hcard : ∀ᶠ N in atTop, (T N).card ≤ k N)
    (hv : Tendsto (fun N =>
      scale N * (menuErr (normCut ht (height N)) (K N) (T N) (hne N)) ^ t) atTop (𝓝 c)) :
    Tendsto (fun N => ((T N).card:ℝ)/k N) atTop (𝓝 1) ∧
    TendstoUniformly (fun N => cutCDF (T N)) F atTop := by
  refine hl T (hcard.mono fun N h => ⟨hne N,h⟩) (hv.congr' ?_)
  filter_upwards [hd,hb,hK] with N hn hb' h
  rw [menuValue_eq ht hb' hn (hne N) h.1 h.2.1 h.2.2]

theorem transfer_matrices (ht : 1 ≤ t) {a : ℕ → ℝ}
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (ha : ∀ᶠ N in atTop, 0 < a N ∧ 2*(a N)^3 = height N)
    (hs : ∀ᶠ N in atTop, 0 ≤ scale N)
    {K : (N : ℕ) → Set (Schatten 𝕜 (d N) ht)}
    (hK : ∀ᶠ N in atTop, IsCompact (K N) ∧ Metric.sphere 0 1 ⊆ K N ∧
      K N ⊆ Metric.closedBall 0 1)
    (hl : Tendsto (edgeProblem d k height scale t).optimum atTop (𝓝 c)) :
    Tendsto (fun N => scale N * (W_R (cubic ht (a N)) (K N) (k N)) ^ t) atTop (𝓝 c) ∧
    Tendsto (fun N => scale N * (W_M (cubic ht (a N)) (K N) (k N)) ^ t) atTop (𝓝 c) := by
  have he := (hd.and ((hk.eventually_ge_atTop 1).and (ha.and (hs.and hK)))).mono
    fun _ ⟨hn,hk',⟨ha',he⟩,hs',hK',hl',hu⟩ => cubic_optimum_eq ht ha' he hs' hn hk' hK' hl' hu
  exact ⟨hl.congr' (he.mono fun _ h => h.1),hl.congr' (he.mono fun _ h => h.2)⟩

/-- CUBIC-TRANSITION §2. Both native values, and the limiting
distribution of all asymptotically optimal counts divided by n. -/
theorem fixed_matrix_limit (ht : 1 ≤ t) (hζ : ζ ∈ Ioo (0:ℝ) 1)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : ∀ᶠ N in atTop, 0 < a N ∧ 2*(a N)^3 = fixedHeight t ζ (d N))
    {K : (N : ℕ) → Set (Schatten 𝕜 (d N) ht)}
    (hK : ∀ᶠ N in atTop, IsCompact (K N) ∧ Metric.sphere 0 1 ⊆ K N ∧
      K N ⊆ Metric.closedBall 0 1) :
    Tendsto (fun N => (k N:ℝ) * (W_R (cubic ht (a N)) (K N) (k N)) ^ t)
      atTop (𝓝 (fixedJ t ζ)) ∧
    Tendsto (fun N => (k N:ℝ) * (W_M (cubic ht (a N)) (K N) (k N)) ^ t)
      atTop (𝓝 (fixedJ t ζ)) ∧
    CutLimit d k (fun N => fixedHeight t ζ (d N)) (fun N => (k N:ℝ)) t (fixedJ t ζ)
      (fun x => (∫ u in (0:ℝ)..min 1 (max 0 x), fixedH t ζ u) / fixedJ t ζ) := by
  obtain ⟨hl,hc⟩ := fixed_edge_spacing ht ⟨hζ.1.le,hζ.2⟩ hd hk hkd
  have hs : ∀ᶠ N in atTop, 0 ≤ (k N:ℝ) := Eventually.of_forall fun _ => Nat.cast_nonneg _
  obtain ⟨hr,hm⟩ := transfer_matrices (height := fun N => fixedHeight t ζ (d N))
    (scale := fun N => (k N:ℝ)) ht hd hk ha hs hK hl
  exact ⟨hr,hm,transfer_cuts ht hd
    (Eventually.of_forall fun _ => fixedHeight_nonneg _ hζ.1.le _) hs hc⟩

end StructureCompetition.CubicTransition
