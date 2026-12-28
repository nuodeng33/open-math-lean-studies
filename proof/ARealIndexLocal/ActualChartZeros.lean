module

public import ARealIndexLocal.OriginalCharts
public import ARealIndexLocal.FiniteStationary

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric AQuadricParam AResultant.Generic Filter Topology Set
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section
variable (d : Input ℝ)

theorem disk_chart_zero (ht : d.T≠0) (hd : d.disc≠0) (hη : eta d<0)
    (sg : ℝ) (hsg : sg^2=1) (p : ℝ × ℝ) :
    planeField (diskPotential d sg) p=0 ↔ d.stationary (diskB d sg p).1 (diskB d sg p).2.1 (diskB d sg p).2.2 := by
  have hpos : 0<sg*(std d (diskB d sg p)).1 := by
    unfold diskB
    rw [std_unstd d ht]
    change 0<sg*(sg*Real.sqrt (p.1^2+p.2^2-eta d))
    rw [←mul_assoc,←pow_two,hsg,one_mul]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_nonneg p.1,sq_nonneg p.2])
  have hcont : ContinuousAt (fun x : ℝ × ℝ × ℝ => sg*(std d x).1) (diskB d sg p) :=
    continuousAt_const.mul (std_smooth d _).continuousAt.fst
  have hright : ∀ᶠ x in 𝓝 (diskB d sg p), d.constraint x.1 x.2.1 x.2.2=0 → diskB d sg (diskC d x)=x := by
    filter_upwards [continuousAt_const.eventually_lt hcont hpos] with x hx
    intro hs
    exact diskB_diskC d ht sg hsg x hs hx.le
  exact zero_chart_iff_stationary d hd (diskB d sg) (diskC d) p
    ((diskB_smooth d sg hη p).differentiableAt (by norm_num))
    ((diskC_smooth d _).differentiableAt (by norm_num))
    ((diskPotential_smooth d sg hη p).differentiableAt (by norm_num))
    (diskB_surface d ht hη sg hsg p)
    (Filter.Eventually.of_forall (diskB_surface d ht hη sg hsg))
    (diskC_diskB d ht sg p) hright

theorem ring_chart_zero (ht : d.T≠0) (hd : d.disc≠0) (hη : 0<eta d)
    (m : ℝ) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    planeField (ringPotential d m) p=0 ↔ d.stationary (ringB d m p).1 (ringB d m p).2.1 (ringB d m p).2.2 := by
  have hpos : 0<m+(std d (ringB d m p)).1 := by
    unfold ringB
    rw [std_unstd d ht]
    change 0<m+(rad2 p-m)
    linarith
  have hr : 0<rad2 (std d (ringB d m p)).2 := by
    unfold ringB
    rw [std_unstd d ht,ringBack_rad _ _ hη p hp]
    positivity
  have hcont : ContinuousAt (fun x : ℝ × ℝ × ℝ => m+(std d x).1) (ringB d m p) :=
    continuousAt_const.add (std_smooth d _).continuousAt.fst
  have hright : ∀ᶠ x in 𝓝 (ringB d m p), d.constraint x.1 x.2.1 x.2.2=0 → ringB d m (ringC d m x)=x := by
    filter_upwards [continuousAt_const.eventually_lt hcont hpos] with x hx
    intro hs
    exact ringB_ringC d ht hη m x hs hx
  have hpnear : ∀ᶠ q in 𝓝 p, 0<rad2 q :=
    continuousAt_const.eventually_lt (rad2_smooth p hp).continuousAt hp
  have hsurf : ∀ᶠ q in 𝓝 p, d.constraint (ringB d m q).1 (ringB d m q).2.1 (ringB d m q).2.2=0 :=
    hpnear.mono (ringB_surface d ht hη m)
  exact zero_chart_iff_stationary d hd (ringB d m) (ringC d m) p
    ((ringB_smooth d m hη p hp).differentiableAt (by norm_num))
    ((ringC_smooth d m _ hr).differentiableAt (by norm_num))
    ((ringPotential_smooth d m hη p hp).differentiableAt (by norm_num))
    (ringB_surface d ht hη m p hp) hsurf (ringC_ringB d ht hη m p hp) hright

theorem disk_zeros_finite (hop : specialize d actualFullOpen≠0) (hη : eta d<0) (sg : ℝ) (hsg : sg^2=1) :
    {p : ℝ × ℝ | planeField (diskPotential d sg) p=0}.Finite := by
  have hG := (actual_principal_conditions d _ hop).1
  have := finite_real_stationary d hop
  let f : {p : ℝ × ℝ // planeField (diskPotential d sg) p=0} →
      {q : ℝ × ℝ × ℝ // d.stationary q.1 q.2.1 q.2.2} := fun p =>
    ⟨diskB d sg p.val,(disk_chart_zero d hG.t hG.smooth hη sg hsg p.val).mp p.property⟩
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have h := congrArg (diskC d ∘ Subtype.val) he
    simpa [f,Function.comp_def,diskC_diskB d hG.t sg] using h
  have := Finite.of_injective f hf
  exact Set.toFinite _

theorem ring_zeros_finite (hop : specialize d actualFullOpen≠0) (hη : 0<eta d) (m : ℝ) :
    {p : ℝ × ℝ | 0<rad2 p ∧ planeField (ringPotential d m) p=0}.Finite := by
  have hG := (actual_principal_conditions d _ hop).1
  have := finite_real_stationary d hop
  let f : {p : ℝ × ℝ // 0<rad2 p ∧ planeField (ringPotential d m) p=0} →
      {q : ℝ × ℝ × ℝ // d.stationary q.1 q.2.1 q.2.2} := fun p =>
    ⟨ringB d m p.val,(ring_chart_zero d hG.t hG.smooth hη m p.val p.property.1).mp p.property.2⟩
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    have h := congrArg (ringC d m ∘ Subtype.val) he
    change ringC d m (ringB d m p.val)=ringC d m (ringB d m q.val) at h
    rwa [ringC_ringB d hG.t hη m p.val p.property.1,ringC_ringB d hG.t hη m q.val q.property.1] at h
  have := Finite.of_injective f hf
  exact Set.toFinite _
end
end MultiplicationBudget.ARealIndexLocal
