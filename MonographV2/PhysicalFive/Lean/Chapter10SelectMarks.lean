import Chapter10SelectAffine
import FiniteRealGerms

/-! Values on the three true branches and the true first jet at the double mark. -/

namespace StructureCompetition.Physical45.CompensationRoots.Selection
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

open Set Filter Topology

def Datum.offset (p : Datum) (y : ℝ) : Fin 5 → ℝ :=
  Fin.cases p.h (upperPositive p.a p.l p.e 0 (-1-y) 0)

def Datum.tilt (p : Datum) (y : ℝ) : Fin 5 → ℝ :=
  Fin.cases p.s (fun j => upperPositive p.a p.l p.e 1 ((-1-y)+tangentSlope y) 0 j -
    upperPositive p.a p.l p.e 0 (-1-y) 0 j)

def Datum.row (p : Datum) (v Y z : ℝ) := upperFive p.a p.l p.e v Y z

theorem center_line (y : ℝ) :
    (center y).offset y = intercept y ∧ (center y).tilt y = gradient y := ⟨rfl, rfl⟩

theorem Fits.mark {p : Datum} {y v z : ℝ} {f : ℝ → ℝ} (h : Fits p y f)
    (hy : y ∈ Ioo lo hi) (hv : Allowed y v)
    (hz : reciprocalRows v (y-tangentSlope y*v) z = (0,0)) (i : Fin 5) :
    p.row v (y-tangentSlope y*v) z i =
      p.offset y i + v*p.tilt y i + Fin.cases (v^2*f v) (fun _ => (0:ℝ)) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [upperArm_unique (upperDen_guard hy hv) (congrArg Prod.snd hz)]
    exact h.value v hv
  · change upperPositive _ _ _ _ (-1-(y-tangentSlope y*v)) z j = _ + _ + 0
    rw [add_zero, show -1-(y-tangentSlope y*v)=(-1-y)+tangentSlope y*v by ring]
    exact upper_common_line _ _ _ _ _ _ _ j

theorem Fits.germ {p : Datum} {y : ℝ} {f : ℝ → ℝ} (h : Fits p y f)
    (hy : y ∈ Ioo lo hi) {Y Z : ℝ → ℝ} (hY : Y 0 = y)
    (vY : HasDerivAt Y (-tangentSlope y) 0)
    (g : ∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v) = (0,0)) (i : Fin 5) :
    p.row 0 (Y 0) (Z 0) i = p.offset y i ∧
    HasDerivAt (fun v => p.row v (Y v) (Z v) i) (p.tilt y i) 0 := by
  constructor
  · have h0 := g.self_of_nhds
    rw [hY] at h0 ⊢
    have hm := h.mark (v:=0) (z:=Z 0) hy (Or.inl rfl) (by simpa using h0) i
    cases i using Fin.cases <;> simpa using hm
  · refine Fin.cases ?_ (fun j => ?_) i
    · have s := (upperConstant_true_jet hY vY g p.a p.l p.e).2
      change HasDerivAt _ (deriv (p.curve y) 0) 0 at s
      rw [h.slope.deriv] at s
      exact s
    · have hx : HasDerivAt (fun v : ℝ => -1-Y v) (tangentSlope y) 0 := by
        simpa only [neg_neg] using vY.const_sub (-1:ℝ)
      exact upper_true_jet (Z:=Z) (A:=-1-y) hx _ _ _ j

/-- The mismatched scalar error is the sole obstruction in all five coefficients. -/
theorem finite_mark {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) (d : Triple) (i : Fin 3) (z : ℝ)
    (hz : reciprocalRows (w i) (y-tangentSlope y*w i) z = (0,0)) :
    let p := assign y w d
    (∀ j, p.row (w i) (y-tangentSlope y*w i) z j =
      p.offset y j + w i*p.tilt y j) ↔ d i = 0 := by
  have hm (j : Fin 5) := (assign_fits hy hp w d).mark hy (Or.inr (hw.root i)) hz j
  simp_rw [signal_value hw d i] at hm
  constructor
  · intro h
    have e := hm 0
    rw [h 0] at e
    change _ = _ + d i at e
    exact (add_eq_left.mp e.symm)
  · intro h j
    rw [hm j, h]
    cases j using Fin.cases <;> simp

theorem actual_marks {y : ℝ} {w : Triple} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hw : Positions y w) (d : Triple) :
    let p := assign y w d
    (∃ Y Z : ℝ → ℝ, AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧ Y 0 = y ∧ Z 0 = zeroArm y ∧
      (∀ᶠ v in 𝓝 (0:ℝ), reciprocalRows v (Y v) (Z v) = (0,0)) ∧
      (∀ j, p.row 0 (Y 0) (Z 0) j = p.offset y j ∧
        HasDerivAt (fun v => p.row v (Y v) (Z v) j) (p.tilt y j) 0)) ∧
    (∀ i, ∃ Y Z : ℝ → ℝ, AnalyticAt ℝ Y (w i) ∧ AnalyticAt ℝ Z (w i) ∧
      Y (w i) = y-tangentSlope y*w i ∧ Z (w i) = upperArm (w i) (Y (w i)) ∧
      (∀ᶠ t in 𝓝 (w i), reciprocalRows t (Y t) (Z t) = (0,0)) ∧
      (∀ᶠ q in 𝓝 (w i,y-tangentSlope y*w i), ∀ z, reciprocalRows q.1 q.2 z = (0,0) →
        Y q.1 = q.2 ∧ Z q.1 = z) ∧
      ((∀ j, p.row (w i) (Y (w i)) (Z (w i)) j =
        p.offset y j + w i*p.tilt y j) ↔ d i = 0)) := by
  constructor
  · obtain ⟨Y,Z,ym,zm,ay,az,vy,g,_⟩ := true_lower_germ hp
    exact ⟨Y,Z,ay,az,ym,zm,g,(assign_fits hy hp w d).germ hy ym vy g⟩
  · intro i
    obtain ⟨Y,Z,ym,zm,ay,az,g,u⟩ := true_finite_lower_germ hy hp (hw.nz i) (hw.root i)
    refine ⟨Y,Z,ay,az,ym,by rw [ym, zm],g,u,?_⟩
    have h := g.self_of_nhds
    rw [ym] at h ⊢
    exact finite_mark hy hp hw d i _ h

#print axioms actual_marks
end
end StructureCompetition.Physical45.CompensationRoots.Selection
