module

public import MAISDecayBasin
public import MAISDecaySelection

@[expose] public section

/-! Common basin-to-event argument. Shrink the local ball at the start:
a strict gap at the designated center then implies the same event for
every time, so no exchange of limits and probabilities is needed. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology MeasureTheory

variable {G : Type} {ι : Type*} [Group G] [Fintype G] [Fintype ι]
variable {r k R ε : ℝ} {y : Weights ι G}
variable {K : Set (Finset (G → ℂ))}

/-- Strict threshold margins, including exclusion of all other classes. -/
structure StrictSupport (ε : ℝ) (K : Set (Finset (G → ℂ))) (z : Weights ι G) : Prop where
  nonzero : 0 < tensorNorm z
  valid : K ⊆ characterClasses G
  inside : ∀ c ∈ K, ε < classWeight z c
  outside : ∀ c ∈ characterClasses G, c ∉ K → classWeight z c < ε

theorem StrictSupport.stable (h : StrictSupport ε K y) :
    ∀ᶠ z in 𝓝 y, keySet (characterClasses G) ε z = K := by
  have hh : ∀ᶠ z in 𝓝 y, ∀ c ∈ characterClasses G, ε ≤ classWeight z c ↔ c ∈ K := by
    apply (finite_characterClasses G).eventually_all.mpr
    intro c hc
    by_cases hu : c ∈ K
    · filter_upwards [(classWeight_continuousAt h.nonzero c).eventually
        (lt_mem_nhds (h.inside c hu))] with z hz
      exact iff_of_true (le_of_lt hz) hu
    · filter_upwards [(classWeight_continuousAt h.nonzero c).eventually
        (gt_mem_nhds (h.outside c hc hu))] with z hz
      exact iff_of_false (not_le.mpr hz) hu
  filter_upwards [hh] with z hz
  ext c
  exact ⟨fun h => (hz c h.1).mp h.2, fun hc => ⟨h.valid hc,(hz c (h.valid hc)).mpr hc⟩⟩

/-- Every preactivation positive at the specified balanced split stays
positive (in particular, on each designated rectangle). -/
def keepsLive (y z : Weights ι G) : Prop :=
  ∀ i a b, 0 < y.1 i a + y.2.1 i b → 0 < z.1 i a + z.2.1 i b

omit [Group G] in
theorem keepsLive_near (y : Weights ι G) : ∀ᶠ z in 𝓝 y, keepsLive y z := by
  unfold keepsLive
  simp only [eventually_all]
  intro i a b h
  have hc : Continuous (fun z : Weights ι G => z.1 i a + z.2.1 i b) := by fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds h)

def allCorrect (y : Weights ι G) : Prop :=
  ∀ a b c, c ≠ a*b → centered y a b c < centered y a b (a*b)

theorem allCorrect.stable (h : allCorrect y) : ∀ᶠ z in 𝓝 y, allCorrect z := by
  unfold allCorrect
  simp only [eventually_all]
  intro a b c hu
  have hf (d : G) : Continuous (fun z : Weights ι G => centered z a b d) := by
    unfold centered center mean networkLogits
    fun_prop
  exact (hf c).continuousAt.eventually_lt (hf (a*b)).continuousAt (h a b c hu)

/-- Conditions needed beyond the dynamical estimate. -/
def basinEvent (ε : ℝ) (K : Set (Finset (G → ℂ))) (correct : Prop)
    (z : Weights ι G) : Prop :=
  keySet (characterClasses G) ε z = K ∧ (correct → allCorrect z)

theorem SlopeBall.event_basin (hy : SlopeBall r k R y) (hk : 0 < k) (hR : 0 < R)
    (hs : StrictSupport ε K y) {correct : Prop} (hc : correct → allCorrect y)
    (hm : ∀ z ∈ Metric.ball y R, energy r z = energy r y → predictor z = predictor y) :
    ∃ U : Set (Weights ι G), IsOpen U ∧ y ∈ U ∧
      (∀ x v, IsClarkeFlow r x v → x 0 ∈ U →
        (∀ t ≥ 0, keepsLive y (x t) ∧ basinEvent ε K correct (x t)) ∧
        ∃ z, Tendsto x atTop (𝓝 z) ∧ IsLocalMin (energy r) z ∧
          keepsLive y z ∧ predictor z = predictor y) ∧
      ∀ τ : ℝ, 0 < τ → ∀ X : Weights ι G → ℝ → Weights ι G,
        (∀ z, X z 0 = z) → (∀ z, ∃ v, IsClarkeFlow r (X z) v) →
        0 < liminf (fun t => iidGaussian ι G τ {z | basinEvent ε K correct (X z t)}) atTop := by
  have hc' : ∀ᶠ z in 𝓝 y, correct → allCorrect z := by
    by_cases ht : correct
    · exact (hc ht).stable.mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (ht h).elim
  have hball : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball y R := Metric.ball_mem_nhds y hR
  have hh : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball y R ∧ keepsLive y z ∧ basinEvent ε K correct z :=
    hball.and
      ((keepsLive_near y).and (hs.stable.and hc'))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hh
  have hy' : SlopeBall r k δ y := fun _ hz => hy _ (hsub hz).1
  obtain ⟨ho,he,hb⟩ := hy'.basin hk hδ
  refine ⟨_,ho,he,?_,?_⟩
  · intro x v h h0
    obtain ⟨ht,z,hz,htz,heq,hmin⟩ := hb x v h h0
    exact ⟨fun t h => (hsub (ht t h)).2,z,htz,hmin,(hsub hz).2.1,hm z (hsub hz).1 heq⟩
  · intro τ hτ X hX hφ
    haveI := iidGaussian_full ι G hτ
    apply (ho.measure_pos (iidGaussian ι G τ) ⟨y,he⟩).trans_le
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    apply measure_mono
    intro z hz
    obtain ⟨v,hv⟩ := hφ z
    exact (hsub ((hb _ _ hv (by rwa [hX])).1 t ht)).2.2

#print axioms StrictSupport.stable
#print axioms SlopeBall.event_basin
end
end MAIS.Decay
