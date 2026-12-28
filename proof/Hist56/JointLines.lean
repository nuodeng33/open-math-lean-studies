module
public import TiltedClosure

@[expose] public section

-- CompetitionEndpoint.lean
section
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Filter Metric
open scoped Topology
noncomputable section

def anchor (support : Nat) : Params := fun g i d =>
  if (g = 9 ∧ i = 0 ∧ d = 56) ∨ (g = 7 ∧ i = 0 ∧ d = support) then 1 else 0
theorem anchor_quad (h : Nat) : quad (anchor h) = (X:Pol)^2 := by simp [quad,anchor]; ring
theorem anchor_quart (h : Nat) : quart (anchor h) = (X:Pol)^4 := by
  simp [quart,affine,anchor_quad,anchor]
  ring
namespace Anchor35
open Path35
theorem at8 : p8 (anchor 12) = (X:Pol)^8 := by
  norm_num [p8,l3,r3,anchor_quad,anchor_quart,anchor]
  ring
theorem at12 : p12 (anchor 12) = (X:Pol)^12 := by
  norm_num [p12,l4,r4,anchor_quad,anchor_quart,at8,anchor]
  ring
theorem at24 : p24 (anchor 12) = (X:Pol)^24 := by
  norm_num [p24,l5,r5,anchor_quad,anchor_quart,at8,at12,anchor]
  ring
theorem at48 : p48 (anchor 12) = (X:Pol)^48 := by
  norm_num [p48,l6,r6,anchor_quad,anchor_quart,at8,at12,at24,anchor]
  ring
theorem at36 : p36 (anchor 12) = (X:Pol)^36 := by
  norm_num [p36,l7,r7,anchor_quad,anchor_quart,at8,at12,at24,at48,anchor]
  ring
theorem at56 : p56 (anchor 12) = (X:Pol)^56 := by
  norm_num [p56,l8,r8,anchor_quad,anchor_quart,at8,at12,at24,at48,at36,anchor]
  ring
theorem endpoint : Path35.output (anchor 12) = (X:Pol)^56 := by norm_num [Path35.output,at56,anchor]
end Anchor35
namespace Anchor32
open Tilt32
theorem at6 : p6 (anchor 8) = (X:Pol)^6 := by
  norm_num [p6,anchor_quad,anchor_quart,anchor]
  ring
theorem at8 : p8 (anchor 8) = (X:Pol)^8 := by
  norm_num [p8,anchor_quad,anchor_quart,at6,anchor]
  ring
theorem at16 : p16 (anchor 8) = (X:Pol)^16 := by
  norm_num [p16,anchor_quad,anchor_quart,at6,at8,anchor]
  ring
theorem at32 : p32 (anchor 8) = (X:Pol)^32 := by
  norm_num [p32,anchor_quad,anchor_quart,at6,at8,at16,anchor]
  ring
theorem at24 : p24 (anchor 8) = (X:Pol)^24 := by
  norm_num [p24,anchor_quad,anchor_quart,at6,at8,at16,at32,anchor]
  ring
theorem at56 : p56 (anchor 8) = (X:Pol)^56 := by
  norm_num [p56,anchor_quad,anchor_quart,at6,at8,at16,at32,at24,anchor]
  ring
theorem endpoint : Tilt32.output (anchor 8) = (X:Pol)^56 := by norm_num [Tilt32.output,at56,anchor]
end Anchor32

def zeroHigh : Base := projectBase ((X:Pol)^56)
theorem tilted_anchor (a : ℝ) : pair zeroHigh a ∈ rawTilted := by
  refine ⟨.t32,shift (anchor 8) a, ?_, ?_⟩
  · rw [tilt_shift]
    change normalized (Tilt32.output (anchor 8) + C a * quart (anchor 8))
    rw [Anchor32.endpoint, anchor_quart]
    norm_num [normalized,coeff_X_pow]
  · rw [tilt_shift,project_add_quart]
    change project (Tilt32.output (anchor 8)) + rise (a • slopeDir (anchor 8)) = pair zeroHigh a
    rw [Anchor32.endpoint]
    have hproj : project ((X:Pol)^56) = pair zeroHigh 0 := by
      simp [project,zeroHigh,coeff_X_pow]
    have hs : slopeDir (anchor 8) = (1,0) := by simp [slopeDir,anchor_quart,coeff_X_pow]
    rw [hproj,hs]
    change pair (zeroHigh+(a*0) • eB) ((0:ℝ)+a*1) = _
    simp

theorem horizontal_anchor : zeroHigh ∈ horizontalBases := by
  refine ⟨project ((X:Pol)^56),?_,rfl⟩
  refine ⟨.h35,anchor 12,?_,?_⟩
  · change normalized (Path35.output (anchor 12))
    rw [Anchor35.endpoint]
    norm_num [normalized,coeff_X_pow]
  · change project (Path35.output (anchor 12)) = _
    rw [Anchor35.endpoint]

def jointBoundary56 : Set Full := closure (rawHorizontal ∪ rawTilted)
theorem normalized_degree56_error (x : Base) :
    (⨆ a : ℝ, infDist (pair x a) jointBoundary56) =
    min (infDist x (closure horizontalBases)) (⨆ a : ℝ, infDist (pair x a) (closure rawTilted)) := by
  rw [jointBoundary56, closure_union, horizontal_closed_image]
  apply quartic_error
  · exact ⟨zeroHigh, subset_closure horizontal_anchor⟩
  · exact ⟨pair zeroHigh 0,subset_closure (tilted_anchor 0)⟩
  · refine ⟨dist x zeroHigh, ?_⟩
    rintro _ ⟨a,rfl⟩
    rw [←dist_same_height x zeroHigh a]
    exact infDist_le_dist_of_mem (subset_closure (tilted_anchor a))

#print axioms Anchor35.endpoint
#print axioms Anchor32.endpoint
#print axioms tilted_anchor
#print axioms normalized_degree56_error

end
end MF25.ChapterSix.HistoryJets
end

-- JointSections.lean
section
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Filter Metric
open scoped Topology
noncomputable section

abbrev Pt := ℝ × ℝ
def normal (u : Pt) : Pt →L[ℝ] ℝ :=
  u.1 • ContinuousLinearMap.snd ℝ ℝ ℝ - u.2 • ContinuousLinearMap.fst ℝ ℝ ℝ
theorem normal_fiber {u p q : Pt} (hu : ‖u‖=1) (he : normal u q = normal u p) :
    ∃ t : ℝ, q = p+t • u := by
  rcases u with ⟨u,v⟩
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  change u*d - v*c = u*b - v*a at he
  by_cases h : u = 0
  · subst u
    have hv : v ≠ 0 := by
      intro h
      subst v
      change ‖(0:Pt)‖ = 1 at hu
      simp at hu
    have hc : c = a := (mul_right_injective₀ hv) (by linarith only [he] : v*c=v*a)
    refine ⟨(d-b)/v, Prod.ext ?_ ?_⟩
    · change c = a+ _*0
      simpa using hc
    · change d = b+(d-b)/v*v
      field_simp
      ring
  · refine ⟨(c-a)/u,Prod.ext ?_ ?_⟩
    · change c = a+(c-a)/u*u
      field_simp
      ring
    · change d = b+(c-a)/u*v
      field_simp
      linarith only [he]

abbrev Upper := Fin 50 → ℝ
def baseAt (h : Upper) (b : ℝ) : Base := WithLp.toLp 2 fun i : Fin 51 =>
  if hi : i.val < 50 then h ⟨i.val,hi⟩ else b
def atPlane (h : Upper) (p : Pt) : Full := pair (baseAt h p.2) p.1
def tiltSlice (h : Upper) : Set Pt := atPlane h ⁻¹' closure rawTilted
def horizSlice (h : Upper) : Set ℝ := baseAt h ⁻¹' closure horizontalBases
def jointSlice (h : Upper) : Set Pt := atPlane h ⁻¹' jointBoundary56

theorem plane_add (h : Upper) (p u : Pt) (t : ℝ) :
    atPlane h (p+t • u) = atPlane h p + rise (t • u) := by
  have hb : baseAt h (p.2+t*u.2) = baseAt h p.2 + (t*u.2) • eB := by
    apply PiLp.ext; intro i
    change (if hi : i.val<50 then h ⟨i.val,hi⟩ else p.2+t*u.2) =
      (if hi : i.val<50 then h ⟨i.val,hi⟩ else p.2) + (t*u.2)*(if i.val=50 then 1 else 0)
    by_cases hi : i.val<50
    · have hn : i.val ≠ 50 := by omega
      simp [hi,hn]
    · have he : i.val=50 := by omega
      simp [he]
  exact congrArg (fun a => pair a (p.1+t*u.1)) hb

theorem slice_lines {h : Upper} {p : Pt} (hp : p ∈ tiltSlice h) :
    ∃ u : Pt, ‖u‖=1 ∧ ∀ t : ℝ, p+t • u ∈ tiltSlice h := by
  obtain ⟨u,hu,hl⟩ := tilted_closed_lines _ hp
  refine ⟨u,hu,?_⟩
  intro t
  change atPlane h (p+t • u) ∈ closure rawTilted
  rw [plane_add]; exact hl t

def Family (h : Upper) := {p : Pt × Pt //
  p.1 ∈ tiltSlice h ∧ ‖p.2‖=1 ∧ ∀ t : ℝ, p.1+t • p.2 ∈ tiltSlice h}
def normalAt {h : Upper} (s : Family h) : Pt →L[ℝ] ℝ := normal s.val.2
def levelAt {h : Upper} (s : Family h) : ℝ := normalAt s s.val.1

theorem tilted_complement (h : Upper) : (tiltSlice h)ᶜ =
    outside (normalAt (h:=h)) levelAt := by
  ext q
  constructor
  · intro hq s he
    have hmem := s.property
    obtain ⟨t,rfl⟩ := normal_fiber hmem.2.1 he
    exact hq (hmem.2.2 t)
  · intro hq hmem
    obtain ⟨u,hu,hl⟩ := slice_lines hmem
    exact hq ⟨(q,u),hmem,hu,hl⟩ rfl

theorem joint_complement (h : Upper) : (jointSlice h)ᶜ =
    (tiltSlice h)ᶜ ∩ Prod.snd ⁻¹' (horizSlice h)ᶜ := by
  ext z
  change (¬ atPlane h z ∈ jointBoundary56) ↔ ((¬ atPlane h z ∈ closure rawTilted) ∧ (¬ baseAt h z.2 ∈ closure horizontalBases))
  rw [jointBoundary56,closure_union,horizontal_closed_image,mem_union]
  change (¬(baseAt h z.2 ∈ closure horizontalBases ∨ atPlane h z ∈ closure rawTilted)) ↔ _
  tauto

theorem normalized_degree56_missing_component (h : Upper) (q : Pt) (hq : q ∈ (jointSlice h)ᶜ) :
    connectedComponentIn (jointSlice h)ᶜ q = connectedComponentIn (tiltSlice h)ᶜ q ∩
      Prod.snd ⁻¹' connectedComponentIn (horizSlice h)ᶜ q.2 := by
  rw [joint_complement, tilted_complement] at hq ⊢
  exact missing_component _ _ _ _ hq
theorem normalized_degree56_tilt_chamber (h : Upper) (q : Pt) :
    Convex ℝ (connectedComponentIn (tiltSlice h)ᶜ q) := by
  rw [tilted_complement]
  exact chamber_convex _ _ _
#print axioms normalized_degree56_missing_component
#print axioms normalized_degree56_tilt_chamber

end
end MF25.ChapterSix.HistoryJets
end

-- MovingLineTolerance.lean
section
/-! Moving-block, positive-tolerance projection test for the actual eleven-tilt union.
All distances below use the genuine 52-dimensional Euclidean coefficient metric. -/
namespace MF25.ChapterSix.HistoryJets
open Polynomial Set MF25.ChapterSix.Quartic Filter Metric
open scoped Topology BigOperators
noncomputable section
def upperSq (h k : Upper) : ℝ := ∑ i, (h i - k i)^2
def planeSq (p q : Pt) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2

private theorem base_cast (h : Upper) (b : ℝ) (i : Fin 50) : baseAt h b i.castSucc = h i := by
  change (if hi : i.val < 50 then h ⟨i.val,hi⟩ else b) = h i
  simp [i.isLt]
private theorem base_last (h : Upper) (b : ℝ) : baseAt h b (Fin.last 50) = b := by
  simp [baseAt,PiLp.toLp_apply]
theorem atPlane_sq (h k : Upper) (p q : Pt) :
    dist (atPlane h p) (atPlane k q)^2 = upperSq h k + planeSq p q := by
  rw [WithLp.prod_dist_eq_of_L2,Real.sq_sqrt (by positivity)]
  change dist (baseAt h p.2) (baseAt k q.2)^2 + dist p.1 q.1^2 = _
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_castSucc]
  simp_rw [base_cast,base_last,Real.dist_eq,sq_abs]
  unfold upperSq planeSq
  ring

theorem atPlane_cover (z : Full) : ∃ h : Upper, ∃ p : Pt, atPlane h p = z := by
  refine ⟨fun i=>z.fst i.castSucc,(z.snd,z.fst (Fin.last 50)),?_⟩
  apply (WithLp.ofLp_injective 2)
  apply Prod.ext
  · apply PiLp.ext; intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · exact base_last (fun j=>z.fst j.castSucc) (z.fst (Fin.last 50))
    · exact base_cast (fun j=>z.fst j.castSucc) (z.fst (Fin.last 50)) j
  · rfl

/-- Standard Euclidean normal, without a spurious conversion from the sup norm on Pt. -/
structure NormalLine where
  a : ℝ
  b : ℝ
  c : ℝ
  unit : a^2 + b^2 = 1

def onLine (s : NormalLine) (w : Pt) : Prop := s.a*w.1 + s.b*w.2 = s.c
def errLine (s : NormalLine) (w : Pt) : ℝ := s.a*w.1+s.b*w.2-s.c
def foot (s : NormalLine) (w : Pt) : Pt :=
  (w.1-errLine s w*s.a, w.2-errLine s w*s.b)
theorem foot_mem (s : NormalLine) (w : Pt) : onLine s (foot s w) := by
  change s.a*(w.1-errLine s w*s.a)+s.b*(w.2-errLine s w*s.b)=s.c
  unfold errLine
  linear_combination -(s.a*w.1+s.b*w.2-s.c)*s.unit
theorem foot_sq (s : NormalLine) (w : Pt) : planeSq w (foot s w) = (errLine s w)^2 := by
  unfold planeSq foot
  dsimp only
  linear_combination (errLine s w)^2*s.unit
theorem normal_lower (s : NormalLine) {v w : Pt} (hv : onLine s v) :
    (errLine s w)^2 ≤ planeSq w v := by
  let u:=w.1-v.1
  let t:=w.2-v.2
  have he : errLine s w = s.a*u+s.b*t := by
    unfold errLine u t
    unfold onLine at hv
    linarith only [hv]
  rw [he]
  change _ ≤ u^2+t^2
  calc (s.a*u+s.b*t)^2 ≤ (s.a*u+s.b*t)^2 + (s.a*t-s.b*u)^2 := le_add_of_nonneg_right (sq_nonneg _)
       _ = (s.a^2+s.b^2)*(u^2+t^2) := by ring
       _ = _ := by rw [s.unit,one_mul]

def present (h : Upper) (s : NormalLine) : Prop := ∀ v, onLine s v → v∈tiltSlice h

theorem through_line {h : Upper} {v : Pt} (hv : v∈tiltSlice h) :
    ∃ s : NormalLine, onLine s v ∧ present h s := by
  obtain ⟨u, hu, hull⟩ := slice_lines hv
  let n:=Real.sqrt (u.1^2+u.2^2)
  have nz : 0<n := by
    apply Real.sqrt_pos_of_pos
    by_contra! hh
    have h₁ : u.1 = 0 := by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    have h₂ : u.2 = 0 := by nlinarith [sq_nonneg u.1,sq_nonneg u.2]
    have hz : u=0 := Prod.ext h₁ h₂
    simp [hz] at hu
  have ns : n^2=u.1^2+u.2^2 := Real.sq_sqrt (by positivity)
  let s : NormalLine := ⟨-u.2/n, u.1/n, (-u.2*v.1+u.1*v.2)/n,by
    field_simp
    nlinarith only [ns]⟩
  refine ⟨s,?_,?_⟩
  · change (-u.2/n)*v.1+(u.1/n)*v.2= (-u.2*v.1+u.1*v.2)/n
    ring
  · intro w hw
    change (-u.2/n)*w.1+(u.1/n)*w.2= (-u.2*v.1+u.1*v.2)/n at hw
    field_simp at hw
    have he : normal u w = normal u v := by
      change u.1*w.2-u.2*w.1 = u.1*v.2-u.2*v.1
      linarith only [hw]
    obtain ⟨t,ht⟩ := normal_fiber hu he
    rw [ht]; exact hull t

theorem actual_tilt_tolerance (h : Upper) (w : Pt) (η : ℝ) (hη : 0≤η) :
    infDist (atPlane h w) (closure rawTilted) ≤ η ↔
    ∃ k : Upper, ∃ s : NormalLine, present k s ∧ upperSq h k+(errLine s w)^2 ≤ η^2 := by
  constructor
  · intro hx
    obtain ⟨y,hy,hd⟩ := isClosed_closure.exists_infDist_eq_dist
      (show (closure rawTilted).Nonempty from ⟨_,subset_closure (tilted_anchor 0)⟩) (atPlane h w)
    obtain ⟨k,v,rfl⟩ := atPlane_cover y
    obtain ⟨s,hv,hs⟩ := through_line (show v∈tiltSlice k from hy)
    refine ⟨k,s,hs,?_⟩
    rw [hd] at hx
    exact (add_le_add_right (normal_lower (w:=w) s hv) _).trans
      (by rw [← atPlane_sq];exact pow_le_pow_left₀ dist_nonneg hx 2)
  · rintro ⟨k,s,hs,hb⟩
    have hy : atPlane k (foot s w) ∈ closure rawTilted := hs _ (foot_mem s w)
    apply (infDist_le_dist_of_mem hy).trans
    have hh := atPlane_sq h k w (foot s w)
    rw [foot_sq] at hh
    exact (sq_le_sq₀ dist_nonneg hη).mp (hh.trans_le hb)
/-- Original interval (6), including the all-or-nothing case for horizontal lines. -/
def intervalTest (s : NormalLine) (a b r : ℝ) : Prop :=
  if s.a=0 then |s.b*b-s.c|≤r else
    let m := (s.c-s.b*b)/s.a
    a ∈ Icc (m-r/|s.a|) (m+r/|s.a|)

theorem interval_iff (s : NormalLine) (a b r : ℝ) :
    intervalTest s a b r ↔ |errLine s (a,b)|≤r := by
  unfold intervalTest errLine
  dsimp only
  split
  next hp => simp [hp]
  next hp =>
    let m := (s.c-s.b*b)/s.a
    have he : s.a*a+s.b*b-s.c = (a-m)*s.a := by
      unfold m;field_simp;ring
    rw [he,abs_mul,←le_div_iff₀ (abs_pos.mpr hp),abs_sub_le_iff]
    change (m-r/|s.a|≤a ∧ a≤m+r/|s.a|) ↔ (a-m≤r/|s.a| ∧ m-a≤r/|s.a|)
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

theorem actual_interval_tolerance (h : Upper) (a b η : ℝ) (hη : 0≤η) :
    infDist (atPlane h (a,b)) (closure rawTilted) ≤ η ↔
    ∃ k : Upper, ∃ s : NormalLine, present k s ∧ upperSq h k ≤ η^2 ∧
        intervalTest s a b (Real.sqrt (η^2-upperSq h k)) := by
  rw [actual_tilt_tolerance h (a,b) η hη]
  constructor
  · rintro ⟨k,s,hs,hb⟩
    have h₀ : upperSq h k ≤ η^2 := by linarith only [hb,sq_nonneg (errLine s (a,b))]
    refine ⟨k,s,hs,h₀,(interval_iff ..).mpr ?_⟩
    apply (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr h₀)).mpr
    rw [sq_abs]; linarith only [hb]
  · rintro ⟨k,s,hs,h₀,hb⟩
    have hh := (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr h₀)).mp ((interval_iff ..).mp hb)
    rw [sq_abs] at hh
    exact ⟨k,s,hs,by linarith only [hh]⟩

/-- Tilted worst error at (h,B) is at most η precisely when moving-block
line intervals cover all A.  Does not assume semialgebraic finiteness. -/
theorem actual_worst_tilt_iff_cover (h : Upper) (b η : ℝ) (hη : 0≤η) :
    (⨆ a : ℝ, infDist (atPlane h (a,b)) (closure rawTilted)) ≤ η ↔
    ∀ a : ℝ, ∃ k : Upper, ∃ s : NormalLine, present k s ∧ upperSq h k ≤ η^2 ∧
      intervalTest s a b (Real.sqrt (η^2-upperSq h k)) := by
  have hb : BddAbove (range fun a : ℝ=>infDist (atPlane h (a,b)) (closure rawTilted)) := by
    refine ⟨dist (baseAt h b) zeroHigh,?_⟩
    rintro _ ⟨a,rfl⟩
    rw [←dist_same_height (baseAt h b) zeroHigh a]
    exact infDist_le_dist_of_mem (subset_closure (tilted_anchor a))
  constructor
  · intro hw a
    exact (actual_interval_tolerance h a b η hη).mp ((le_ciSup hb a).trans hw)
  · intro hh
    exact ciSup_le fun a=>(actual_interval_tolerance h a b η hη).mpr (hh a)
#print axioms actual_tilt_tolerance
#print axioms actual_interval_tolerance
#print axioms actual_worst_tilt_iff_cover
end
end MF25.ChapterSix.HistoryJets
end
