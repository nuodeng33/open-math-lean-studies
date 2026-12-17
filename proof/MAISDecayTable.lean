module

public import MAISDecayCenters

@[expose] public section

/-! Separate purely static assertions from the remaining local geometry.
No assumptions of convergence enter the static table. -/
namespace MAIS.CosetSelection
open MAIS.Decay Set Filter Topology MeasureTheory
noncomputable section

variable {J : Type} [Fintype J] {C : J → Cell} {f : S5 → ℝ} {S : Set (S5 → ℂ)}

def margin (f : S5 → ℝ) (m : ℝ) :=
  ∀ a b c : S5, c ≠ a*b → m ≤ f (error a b (a*b)) - f (error a b c)

theorem realizes.correct (hx : realizes (network C) f) {m : ℝ} (hp : 0 < m)
    (hm : margin f m) : allCorrect (network C) := by
  intro a b c hc
  unfold centered Decay.center
  rw [sub_lt_sub_iff_right,hx a b c,hx a b (a*b)]
  exact sub_pos.mp (hp.trans_le (hm a b c hc))

def goodTilt {J : Type} [Fintype J] (C : J → Cell) (n : ℕ) (p : ℝ) : Prop :=
  let L := networkLogits (network C).1 (network C).2.1 (network C).2.2
  ∀ a b : S5, (∀ c, L a b c ≤ L a b (a*b)) ∧
    (∑ c, if L a b c = L a b (a*b) then 1 else 0 : ℕ) = n ∧
    predictor (network C) a b (a*b) = p

theorem static_table :
    (∃ t : ℝ, Real.log (9/5) < t ∧ t < Real.log 2 ∧
      (∀ i, 1-fiveTilt (pointSet i) (Real.exp t) / fiveTilt permutations (Real.exp t)
        = 10*(5265/84938 : ℝ)) ∧
      Circuit (cellsOne t) (pointScore Finset.univ t) {standard} ∧
      margin (pointScore Finset.univ t) (2*t)) ∧
    (Circuit cellsTwo rowTwoScore {standard,signs} ∧ margin rowTwoScore (Real.log 2)) ∧
    (Circuit cellsThree (tiltScore false) (tiltedSupport false) ∧
      goodTilt cellsThree 12 (147/2000)) ∧
    (Circuit cellsFour (tiltScore true) (tiltedSupport true) ∧
      goodTilt cellsFour 6 (343/3000)) := by
  obtain ⟨t,hl,hu,ht⟩ := five_balanced_boost
  have hp := (Real.log_pos (by norm_num : (1:ℝ)<9/5)).trans hl
  exact ⟨⟨t,hl,hu,ht,circuit_one hp,five_point_margin hp⟩,
    ⟨circuit_two,four_point_parity_margin (Real.log_pos (by norm_num))
      (Real.log_pos (by norm_num)).le⟩,
    ⟨circuit_three,fun a b => tilt_readout false _ circuit_three.scores a b⟩,
    ⟨circuit_four,fun a b => tilt_readout true _ circuit_four.scores a b⟩⟩

def localGeometry (r : ℝ) (C : J → Cell) :=
  ∃ k > 0, ∃ R > 0, SlopeBall r k R (network C) ∧
    ∀ z ∈ Metric.ball (network C) R, energy r z = energy r (network C) →
      networkLogits z.1 z.2.1 z.2.2 =
        networkLogits (network C).1 (network C).2.1 (network C).2.2

/-- Local geometry is an explicit remaining obligation, not part of
Circuit, and it makes no reference to integral curves. -/
theorem Circuit.basin_of_geometry (h : Circuit C f S) {r : ℝ} (hg : localGeometry r C)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/20) {correct : Prop}
    (hc : correct → allCorrect (network C)) :
    ∃ U : Set (Weights J S5), IsOpen U ∧ network C ∈ U ∧
      (∀ x v, IsClarkeFlow r x v → x 0 ∈ U →
        (∀ t ≥ 0, keepsLive (network C) (x t) ∧ basinEvent ε (parts S) correct (x t)) ∧
        ∃ z, Tendsto x atTop (𝓝 z) ∧ IsLocalMin (energy r) z ∧
          keepsLive (network C) z ∧ predictor z = predictor (network C)) ∧
      ∀ τ : ℝ, 0 < τ → ∀ X : Weights J S5 → ℝ → Weights J S5,
        (∀ z, X z 0 = z) → (∀ z, ∃ v, IsClarkeFlow r (X z) v) →
        0 < liminf (fun t => iidGaussian J S5 τ {z | basinEvent ε (parts S) correct (X z t)}) atTop := by
  obtain ⟨k,hk,R,hR,hs,hm⟩ := hg
  apply hs.event_basin hk hR (h.support ε hε he) hc
  intro z hz heq
  funext a b c
  unfold predictor
  rw [hm z hz heq]

#print axioms static_table
#print axioms Circuit.basin_of_geometry
end
end MAIS.CosetSelection
