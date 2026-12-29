module

public import RankCompetition.TR05.JetSimultaneous
public import RankCompetition.TR05.JetContact

/-!
Stationarity along all the prescribed splitting branches.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group

variable {I X D V Z : Type} [Fintype I] {b : I → ℕ}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

abbrev Plane := ℝ × ℝ

def through (F : Plane × Z → V) (a : ℝ) := ray F (a,1)

def mark (L : Plane × Z → X) (a : ℝ) (y : ℝ × Z) := L ((y.1*a,y.1),y.2)

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] in
private theorem hold {k : ℕ} (A : X → D →ₗ[ℝ] V) (u : Fin k → X)
    (F : Plane × Z → V) (L : Plane × Z → X) (z : Z) (α : Fin k → ℝ)
    (hf : AnalyticAt ℝ F (0,z)) (hl : AnalyticAt ℝ L (0,z))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), L ((t,0),z) = value u t)
    (hbase : ∀ t, F ((t,0),z) = F (0,z))
    (ht : ∀ j, ∀ᶠ y in 𝓝[≠] (0:ℝ) ×ˢ 𝓝 z,
      (A (mark L (α j) y)).range ≤ tangentImage (through F (α j)) y)
    (hr : ∀ j, ∀ᶠ y in 𝓝 ((0:ℝ),z),
      finrank ℝ (tangentImage (through F (α j)) y) ≤ finrank ℝ (center F z)) :
    ∃ f : Plane → X, AnalyticAt ℝ f 0 ∧ (∀ᶠ t in 𝓝 (0:ℝ), f (t,0) = value u t) ∧
      ∀ j, ∀ᶠ s in 𝓝[≠] (0:ℝ), (A (f (s * α j,s))).range ≤ center F z := by
  obtain ⟨c,hc,h₀,hfix,hm⟩ := simultaneous F z hf
  let f : Plane → X := fun w => L (w,c w)
  have hi : AnalyticAt ℝ f 0 := AnalyticAt.comp (f := fun w => (w,c w))
    (by simpa [h₀] using hl) (analyticAt_id.prod hc)
  refine ⟨f,hi,?_,?_⟩
  · have hu : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [he,hu.eventually hfix] with t htv hu'
    simpa [f,hu' (hbase t)] using htv
  intro j
  let v : Plane := (α j,1)
  have hs : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hcv : Tendsto (fun s : ℝ => c (s • v)) (𝓝[≠] 0) (𝓝 z) := by
    have hvs : Tendsto (fun s : ℝ => s • v) (𝓝[≠] 0) (𝓝 0) := by simpa using hs.smul_const v
    simpa [h₀,Function.comp_def] using hc.continuousAt.tendsto.comp hvs
  have ha := (tendsto_id.prodMk hcv).eventually (ht j)
  filter_upwards [ha, (hm v (hr j)).filter_mono nhdsWithin_le_nhds] with s hs' hms
  rw [← hms]
  simpa only [mark,through,f,v,Prod.smul_mk,smul_eq_mul,mul_one,id_eq] using hs'

/-- A deficient center forces rank growth along some prescribed line. -/
theorem gain (A : X → D →ₗ[ℝ] V) (ha : ∀ d, PMap (fun x => A x d))
    {α : Table b ℝ} (h : ∀ i, Function.Injective (α i))
    {y : Table b X} (hy : Function.Injective (frame b A y)) :
    General (fun u : Table b X =>
      ∀ (F : I → Plane × Z → V) (L : I → Plane × Z → X)
        (z : Z) (M : Submodule ℝ V),
        (∀ i, AnalyticAt ℝ (F i) (0,z)) →
        (∀ i, AnalyticAt ℝ (L i) (0,z)) →
        (∀ i, ∀ᶠ t in 𝓝 (0:ℝ), L i ((t,0),z) = value (u i) t) →
        (∀ i t, F i ((t,0),z) = F i (0,z)) →
        (∀ i, center (F i) z = M) →
        (∀ i j, ∀ᶠ y in 𝓝[≠] (0:ℝ) ×ˢ 𝓝 z,
          (A (mark (L i) (α i j) y)).range ≤ tangentImage (through (F i) (α i j)) y) →
        finrank ℝ M < (∑ i, b i) * finrank ℝ D →
        ∃ i j, ∃ᶠ y in 𝓝 ((0:ℝ),z),
          finrank ℝ M < finrank ℝ (tangentImage (through (F i) (α i j)) y)) := by
  refine (contact_dimension A ha h hy).mono ?_
  intro u hu F L z M hf hl he hbase hc ht hr
  by_contra hno
  have hlim (i : I) (j : Fin (b i)) : ∀ᶠ y in 𝓝 ((0:ℝ),z),
      finrank ℝ (tangentImage (through (F i) (α i j)) y) ≤ finrank ℝ (center (F i) z) := by
    rw [hc i]
    by_contra hh
    exact hno ⟨i,j,fun hf => hh (hf.mono fun _ hy' => le_of_not_gt hy')⟩
  choose g hg hg₀ hg' using fun i =>
    hold A (u i) (F i) (L i) z (α i) (hf i) (hl i) (he i) (hbase i) (ht i) (hlim i)
  apply hr.not_ge
  apply hu g M hg hg₀
  simpa only [hc] using hg'

end RankCompetition.TR05.Jet
