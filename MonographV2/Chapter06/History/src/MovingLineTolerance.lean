import JointSections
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
