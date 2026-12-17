module

public import MAISDecayGridsChecked

@[expose] public section

/-! Theorem 5, including the limiting predictions on all 120² inputs.
Equality of predictors suffices: logit differences are logarithms of
probability ratios, so an irrelevant row-wise change of gauge drops out. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Set Filter Topology MeasureTheory
variable {J : Type} [Fintype J] {C : J → Cell} {f : S5 → ℝ} {S : Set (S5 → ℂ)}
variable {z y : Weights J S5} {r : ℝ}

def score (z : Weights J S5) := networkLogits z.1 z.2.1 z.2.2

theorem ratio_eq (z : Weights J S5) (a b c d : S5) :
    predictor z a b c / predictor z a b d = Real.exp (score z a b c - score z a b d) := by
  rw [Real.exp_sub]
  exact div_div_div_cancel_right₀ (rowMass_pos (score z a b)).ne' _ _

theorem same_contrast (h : predictor z = predictor y) (a b c d : S5) :
    score z a b c - score z a b d = score y a b c - score y a b d := by
  apply Real.exp_injective
  rw [← ratio_eq,← ratio_eq,h]

def accurate (m : ℝ) (z : Weights J S5) : Prop :=
  allCorrect z ∧ ∀ a b c : S5, c ≠ a*b → m ≤ score z a b (a*b) - score z a b c

def tied (n : ℕ) (p : ℝ) (z : Weights J S5) : Prop :=
  ∀ a b : S5, (∀ c, score z a b c ≤ score z a b (a*b)) ∧
    (∑ c, if score z a b c = score z a b (a*b) then 1 else 0 : ℕ) = n ∧
    predictor z a b (a*b) = p

theorem accurate_limit (hx : realizes (network C) f) {m : ℝ} (hp : 0 < m)
    (hm : margin f m) (h : predictor z = predictor (network C)) :
    accurate m z := by
  have hb (a b c : S5) (hc : c ≠ a*b) : m ≤ score z a b (a*b) - score z a b c := by
    rw [same_contrast h]
    unfold score
    rw [hx a b c,hx a b (a*b)]
    exact hm a b c hc
  refine ⟨?_,hb⟩
  intro a b c hc
  unfold centered Decay.center
  rw [sub_lt_sub_iff_right]
  exact sub_pos.mp (hp.trans_le (hb a b c hc))

theorem tied_limit {n : ℕ} {p : ℝ} (ht : goodTilt C n p)
    (h : predictor z = predictor (network C)) : tied n p z := by
  intro a b
  change tied n p (network C) at ht
  obtain ⟨hl,hn,he⟩ := ht a b
  refine ⟨fun c => ?_,?_,by rw [h,he]⟩
  · rw [← sub_nonpos,same_contrast h]
    exact sub_nonpos.mpr (hl c)
  · rw [← hn]
    refine Finset.sum_congr rfl fun c _ => ?_
    have heq : score z a b c = score z a b (a*b) ↔
        score (network C) a b c = score (network C) a b (a*b) := by
      rw [← sub_eq_zero,same_contrast h,sub_eq_zero]
    simp only [heq]

/-- The open basin and its conclusions. The designated rectangles are
nonempty for every index, and remain active up to and including the limit.
The event holds at all nonnegative times, hence in particular eventually.
The lower bound uses Gaussian outer measure, so includes every measurable
selection and requires no uniform exception set or uniqueness. -/
def SelectionRow (ε r : ℝ) (C : J → Cell) (S : Set (S5 → ℂ))
    (correct : Prop) (P : Weights J S5 → Prop) : Prop :=
  Fintype.card J = 128 ∧
  (∀ j, (∃ a b, (C j).A a ∧ (C j).B b) ∧
    ∀ a b, (C j).A a → (C j).B b → 0 < (network C).1 j a + (network C).2.1 j b) ∧
  ∃ U : Set (Weights J S5), IsOpen U ∧ network C ∈ U ∧
    (∀ x v, IsClarkeFlow r x v → x 0 ∈ U →
      (∀ t ≥ 0, keepsLive (network C) (x t) ∧ basinEvent ε (parts S) correct (x t)) ∧
      ∃ z, Tendsto x atTop (𝓝 z) ∧ IsLocalMin (energy r) z ∧
        keepsLive (network C) z ∧ predictor z = predictor (network C) ∧ P z) ∧
    ∀ τ : ℝ, 0 < τ → ∀ X : Weights J S5 → ℝ → Weights J S5,
      (∀ z, X z 0 = z) → (∀ z, ∃ v, IsClarkeFlow r (X z) v) →
      0 < liminf (fun t => iidGaussian J S5 τ {z | basinEvent ε (parts S) correct (X z t)}) atTop

theorem Circuit.selection (hc : Circuit C f S) (hg : localGeometry r C)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/20) {correct : Prop}
    (ha : correct → allCorrect (network C)) {P : Weights J S5 → Prop}
    (hp : ∀ z, predictor z = predictor (network C) → P z) :
    SelectionRow ε r C S correct P := by
  obtain ⟨U,ho,hn,hx,hl⟩ := hc.basin_of_geometry hg hε he ha
  refine ⟨hc.width,hc.live,U,ho,hn,?_,hl⟩
  intro x v hv hy
  obtain ⟨ht,z,hz,hm,kl,pr⟩ := hx x v hv hy
  exact ⟨ht,z,hz,hm,kl,pr,hp z pr⟩

/-- The four rows in the paper. Here pairResidual is the degree-five
irreducible character on unordered pairs minus that on points. -/
theorem group_decay_four_basins {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/20) :
    (0 < κ₁ ∧ κ₁ < 1/4) ∧ (0 < κ₂ ∧ κ₂ < 1/4) ∧
    (∃ t : ℝ, Real.log (9/5) < t ∧ t < Real.log 2 ∧
      SelectionRow ε (rowRate κ₁) (cellsOne t) {standard} True (accurate (2*t))) ∧
    SelectionRow ε (rowRate κ₁) cellsTwo {standard,signs} True (accurate (Real.log 2)) ∧
    SelectionRow ε (rowRate κ₂) cellsThree {standard,signs} False (tied 12 (147/2000)) ∧
    SelectionRow ε (rowRate κ₂) cellsFour {standard,signs,pairResidual} False (tied 6 (343/3000)) := by
  obtain ⟨⟨t,hl,hu,ht,c1,m1⟩,⟨c2,m2⟩,⟨c3,m3⟩,⟨c4,m4⟩⟩ := static_table
  have hp := (Real.log_pos (by norm_num : (1:ℝ)<9/5)).trans hl
  have hp1 : 0 < 2*t := by positivity
  have hp2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : tiltedSupport false = {standard,signs} := by ext; simp [tiltedSupport]
  have h4 : tiltedSupport true = {standard,signs,pairResidual} := by ext; simp [tiltedSupport]
  rw [h3] at c3
  rw [h4] at c4
  exact ⟨by norm_num [κ₁],by norm_num [κ₂],⟨t,hl,hu,
    c1.selection (geometry_one hp ht) hε he (fun _ => c1.scores.correct hp1 m1)
      (fun _ => accurate_limit c1.scores hp1 m1)⟩,
    c2.selection geometry_two hε he (fun _ => c2.scores.correct hp2 m2)
      (fun _ => accurate_limit c2.scores hp2 m2),
    c3.selection geometry_three hε he False.elim (fun _ => tied_limit m3),
    c4.selection geometry_four hε he False.elim (fun _ => tied_limit m4)⟩

#print axioms group_decay_four_basins
end
end MAIS.CosetSelection
