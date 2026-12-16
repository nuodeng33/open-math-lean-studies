import ParityHistMesh
import ParityHistPermit
import ParityWidth
/-! The Appendix C.4 word cost follows from a one-square, one-block test.
We pay no factor for the length of the uncharged suffix. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


open scoped ENNReal
open MeasureTheory
open MAIS.CoinLine.ParityChart
variable [Fintype ι] {s M b g X L A : ℝ} {W : Guard ι}

theorem square_budget (h : Local D) (hp : ∀ a v, v ∈ slab D → P a v → W a v)
    (hk : 0 < k) (hM : 0 ≤ M) (he : 0 < e)
    (hc : ∀ Z ⊆ collar D s e, ∀ x, ((observed D W Z x (e/2) k).card : ℝ) ≤ M)
    (hs : s ∈ D.span) (hsl : IsCompact (slab D))
    (hi : ∀ i, ContinuousOn (D.F i) (slab D))
    (hL : 1 ≤ L) (hl : ∀ i x y, x ∈ D.box → y ∈ D.box →
      dist (D.F i (0,s,x)) (D.F i (0,s,y)) ≤ L * dist x y)
    (ha : 1 ≤ A) (ha' : M * (49*(L^k)^2) ≤ A^k) (hb : 0 ≤ b) :
    ∃ d H : ℝ, 0 < d ∧ 0 ≤ H ∧ ∀ r T, tube D r T ⊆ collar D s d →
      ∀ r' ≤ r, ∀ n, Budget D (Finset.univ : Finset (Fin n → ι))
        (cell D P r' T) b H (A*b*D.ρ) := by
  let δ := e/2/(k:ℝ)
  have hk' : 0 < (k:ℝ) := by positivity
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨d,hd,hstr⟩ := collar_stretch hδ hs hsl hi hl
  obtain ⟨U,hu⟩ := box_net D (show 0 < e/2 by positivity)
  have hA := zero_le_one.trans ha
  have hsc : 0 ≤ startCost ι k := by unfold startCost;positivity
  refine ⟨min d e,U.card*startCost ι k*A,lt_min hd he,by positivity,?_⟩
  intro r T ht r' hr n
  have hE : tube D r T ⊆ collar D s e := fun z hz =>
    ⟨(ht hz).1,(ht hz).2.1.trans (min_le_right ..),(ht hz).2.2.trans (min_le_right ..)⟩
  have hD : tube D r T ⊆ collar D s d := fun z hz =>
    ⟨(ht hz).1,(ht hz).2.1.trans (min_le_left ..),(ht hz).2.2.trans (min_le_left ..)⟩
  have hst : Stretch D (tube D r T) L δ := fun a z z' hz hz' => hstr a z z' (hD hz) (hD hz')
  have ht' : (k:ℝ)*δ ≤ e/2 := le_of_eq (by unfold δ;field_simp)
  refine budget_of_block h (block_of_stretch (show 0 < e/2 by positivity) hL hδ.le
    hst hk ht' hM ha ha' ?_) hb hu hr n
  intro x
  refine le_trans ?_ (hc _ hE x)
  exact Nat.cast_le.mpr (Finset.card_le_card (observed_mono (fun _ hz => hz.1) hp))

omit [Fintype ι] in
theorem small_tube {d : ℝ} (hd : 0 < d) (D : Dynamics ι) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Icc 0 D.R ∧ r ≤ d ∧ D.A*r^2 < d/2 := by
  have h : Tendsto (fun r : ℝ => D.A*r^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)
      from nhdsWithin_le_nhds).pow 2).const_mul D.A
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds D.hR),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd),
    h.eventually (gt_mem_nhds (show 0 < d/2 by positivity))] with r hr hR hd' he
  exact ⟨⟨le_of_lt hr,le_of_lt hR⟩,le_of_lt hd',he⟩

omit [Fintype ι] in
theorem tube_collar {d r : ℝ} (hr : r ≤ d) (hd : D.A*r^2 < d/2) :
    tube D r (Icc (s-d/2) (s+d/2)) ⊆ collar D s d := by
  rintro z ⟨hz,hr',t,⟨hl,hu⟩,⟨hl',hu'⟩⟩
  refine ⟨hz,hr'.trans hr,?_⟩
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [hd,hl,hu,hl',hu']

#print axioms square_budget

end MAIS.CoinLine.Parity.History
end
/-! A single weak finite-word multiplicity at the exact parameter suffices
for both local C.4 and all neighboring C.5 weak-cell counts. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} {D : Dynamics ι} {P : Guard ι} {Z : Set Row}
  {n k : ℕ} {w : Fin n → ι} {x : Plane} {e : ℝ}


open scoped ENNReal
open MeasureTheory
open MAIS.CoinLine.ParityChart
variable [Fintype ι] {s M b g X L A d : ℝ} {W : Guard ι}

theorem poly_count
    (hc : ∀ Z ⊆ collar D s d, ∀ x, ((observed D W Z x (d/2) k).card : ℝ) ≤ M)
    (hM : 0 ≤ M)
    (U : (Fin k → ι) → Set Plane)
    (hu : ∀ w y, y ∈ U w → ∃ z : ListOf k, Trail D W (collar D s d) w z ∧ (z 0).2.2 = y) :
    PolySize.localCount U (d/2) M := by
  intro E he
  by_cases hv : E.Nonempty
  · obtain ⟨x,hx⟩ := hv
    unfold PolySize.touches
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    apply le_trans _ (hc _ Subset.rfl x)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro w hw
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hw).2
    obtain ⟨z,hz,h0⟩ := hu w y hy'
    exact observed_iff.mpr ⟨z,hz,h0.symm ▸ he y hy x hx⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hv]
    simpa [PolySize.touches] using hM

def AxisData (D : Dynamics ι) (G : Cone D) (P W : Guard ι) (s : ℝ) :=
  ∃ k : ℕ, ∃ M L A b : ℝ,
    0 < k ∧ 0 ≤ M ∧ 1 ≤ L ∧ 1 ≤ A ∧ 0 ≤ b ∧
    M * (49*(L^k)^2) ≤ A^k ∧ A*b*D.ρ < 1 ∧
    (∀ x ∈ D.box, ((pointWords D W k (0,s,x)).card : ℝ) ≤ M) ∧
    (∀ i x y, x ∈ D.box → y ∈ D.box →
      dist (D.F i (0,s,x)) (D.F i (0,s,y)) ≤ L * dist x y) ∧
    ∃ d g : ℝ, 0 < d ∧ 0 < g ∧ Icc (s-d) (s+d) ⊆ D.span ∧
      (∀ t ∈ Icc (s-d) (s+d), idealArea D P t = 0 ∨ g ≤ idealArea D P t) ∧
      (∀ t ∈ Icc (s-d) (s+d), ∀ i v, v ∈ slab D → v.1 = 0 → v.2.1 = t →
        |(base (G.P i v) 0).det|⁻¹ ≤ b)

theorem C4 (h : Local D) (G : Cone D) (hs : IsCompact (slab D))
    (hW : ∀ i, IsClosed {u : Row | W i u})
    (hp : ∀ a v, v ∈ slab D → P a v → W a v)
    {J : Set ℝ} (hh : ∀ s ∈ J, AxisData D G P W s) : LocalCounts D G P J := by
  intro s h₀
  obtain ⟨k,M,L,A,b,hk,hM,hL,hA,hb,hco,hγ,hc,hl,d,g,hd,hg,hspan,hgap,hdet⟩ := hh s h₀
  have hi (i : ι) : ContinuousOn (History.image D i) (slab D) :=
    fun _ hu => (G.diff i _ hu).continuousAt.continuousWithinAt
  have hF (i : ι) : ContinuousOn (D.F i) (slab D) := (hi i).snd.snd
  have hs' : s ∈ D.span := hspan ⟨sub_le_self _ hd.le,le_add_of_nonneg_right hd.le⟩
  obtain ⟨e,he,ho⟩ := fixed_square_count hs hi hW hM hc
  obtain ⟨u,H,hu,hH,hbudget⟩ :=
    square_budget h hp hk hM he ho hs' hs hF hL hl hA hco hb
  let v := min d u
  have hv : 0 < v := lt_min hd hu
  have hvd : v ≤ d := min_le_left _ _
  have hvu : v ≤ u := min_le_right _ _
  have hρ := D.hρ
  let T := Icc (s-v/2) (s+v/2)
  refine ⟨s-v/4,s+v/4,g,b,H,A*b*D.ρ,T,⟨by linarith only [hv],by linarith only [hv]⟩,
    hg,hb,hH,by positivity,hγ,?_,measurableSet_Icc,isCompact_Icc.measure_lt_top,?_,?_⟩
  · rintro t ⟨h₁,h₂⟩
    exact hgap t ⟨by linarith only [h₁,hvd,hv],by linarith only [h₂,hvd,hv]⟩
  · rintro t ⟨h₁,h₂⟩
    exact hdet t ⟨by linarith only [h₁,hvd,hv],by linarith only [h₂,hvd,hv]⟩
  filter_upwards [small_tube (show 0 < v/2 by positivity) D] with r hr
  obtain ⟨hr,hv',ht⟩ := hr
  refine ⟨⟨hr,?_⟩,?_,?_⟩
  · rintro t ⟨hl,hu⟩ y ⟨hl',hu'⟩
    exact hspan ⟨by linarith only [hl,hl',ht,hvd,hv],by linarith only [hu,hu',ht,hvd,hv]⟩
  · simp only [window,band,bound,pow_zero,mul_one]
    exact Icc_subset_Icc (by linarith only [ht]) (by linarith only [ht])
  · have hv' : r ≤ v := by linarith only [hv,hv']
    have he : tube D r T ⊆ collar D s v := tube_collar hv' (by linarith only [hv,ht])
    have hsub : tube D r T ⊆ collar D s u :=
      fun z hz => ⟨(he hz).1,(he hz).2.1.trans hvu,(he hz).2.2.trans hvu⟩
    exact fun r' hr' => hbudget r T hsub r' hr'.2

#print axioms poly_count
#print axioms C4

end MAIS.CoinLine.Parity.History
