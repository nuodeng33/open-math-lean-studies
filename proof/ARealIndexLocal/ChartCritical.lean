module

public import ARealIndexLocal.PolarField
public import AQuadric.Arcs

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Filter Topology Set
noncomputable section

def coordPotential (d : Input ℝ) (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  d.potential (B q).1 (B q).2.1 (B q).2.2

theorem planeField_zero_fderiv (F : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ)
    (h : planeField F p=0) : fderiv ℝ F p=0 := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply ContinuousLinearMap.ext
  intro v
  rw [linear_pairing]
  change fderiv ℝ F p (1,0)=0 at h1
  change fderiv ℝ F p (0,1)=0 at h2
  rw [h1,h2,mul_zero,mul_zero,add_zero]
  rfl

theorem zero_of_critical_chart (d : Input ℝ) (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (p : ℝ × ℝ)
    (smoothB : DifferentiableAt ℝ B p)
    (smoothF : DifferentiableAt ℝ (coordPotential d B) p)
    (surfaceB : ∀ᶠ q in 𝓝 p, d.constraint (B q).1 (B q).2.1 (B q).2.2=0)
    (hc : d.critical (B p).1 (B p).2.1 (B p).2.2) :
    planeField (coordPotential d B) p=0 := by
  have H (v : ℝ × ℝ) : fderiv ℝ (coordPotential d B) p v=0 := by
    let q : ℝ → ℝ × ℝ := fun t => p+t • v
    have hq : HasDerivAt q v 0 := by
      unfold q
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add p
    have hq0 : q 0=p := by simp [q]
    have hB : DifferentiableAt ℝ (B ∘ q) 0 :=
      (hq0 ▸ smoothB).comp 0 hq.differentiableAt
    let aa := fun t => (B (q t)).1
    let bb := fun t => (B (q t)).2.1
    let cc := fun t => (B (q t)).2.2
    have ha : DifferentiableAt ℝ aa 0 := hB.fst
    have hb : DifferentiableAt ℝ bb 0 := hB.snd.fst
    have hk : DifferentiableAt ℝ cc 0 := hB.snd.snd
    have he : ∀ᶠ t in 𝓝 (0:ℝ), d.constraint (aa t) (bb t) (cc t)=0 :=
      (hq.continuousAt.tendsto.mono_right (by rw [hq0])).eventually surfaceB
    have hzero := hc.2 aa bb cc (by simp [aa,hq0]) (by simp [bb,hq0]) (by simp [cc,hq0]) ha hb hk he
    have hd : HasDerivAt (fun t => coordPotential d B (q t)) (fderiv ℝ (coordPotential d B) p v) 0 := by
      have h := (hq0 ▸ smoothF.hasFDerivAt).comp_hasDerivAt 0 hq
      simpa [Function.comp_def, hq0] using h
    exact hd.unique hzero
  exact Prod.ext (H (1,0)) (H (0,1))

theorem critical_of_zero_chart (d : Input ℝ) (B : (ℝ × ℝ) → ℝ × ℝ × ℝ)
    (C : (ℝ × ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (surface : d.constraint (B p).1 (B p).2.1 (B p).2.2=0)
    (smoothC : DifferentiableAt ℝ C (B p))
    (smoothF : DifferentiableAt ℝ (coordPotential d B) p)
    (left : C (B p)=p)
    (right : ∀ᶠ x in 𝓝 (B p), d.constraint x.1 x.2.1 x.2.2=0 → B (C x)=x)
    (hz : planeField (coordPotential d B) p=0) :
    d.critical (B p).1 (B p).2.1 (B p).2.2 := by
  refine ⟨surface,?_⟩
  intro a b c ha hb hc hda hdb hdc hcon
  let x : ℝ → ℝ × ℝ × ℝ := fun t => (a t,b t,c t)
  have hx : DifferentiableAt ℝ x 0 := hda.prodMk (hdb.prodMk hdc)
  have hx0 : x 0=B p := Prod.ext ha (Prod.ext hb hc)
  let q : ℝ → ℝ × ℝ := C ∘ x
  have hq : DifferentiableAt ℝ q 0 := (hx0 ▸ smoothC).comp 0 hx
  have hq0 : q 0=p := by change C (x 0)=p; rw [hx0,left]
  have he : ∀ᶠ t in 𝓝 (0:ℝ), B (q t)=x t := by
    have hright := hx.continuousAt.tendsto.eventually (hx0 ▸ right)
    filter_upwards [hright,hcon] with t H Hc
    exact H Hc
  have hF := smoothF.hasFDerivAt
  rw [planeField_zero_fderiv _ _ hz] at hF
  have hder := (hq0 ▸ hF).comp_hasDerivAt 0 hq.hasDerivAt
  have hzero : HasDerivAt (fun t => coordPotential d B (q t)) 0 0 := by simpa [Function.comp_def, hq0] using hder
  apply hzero.congr_of_eventuallyEq
  filter_upwards [he] with t H
  unfold coordPotential
  rw [H]

theorem zero_chart_iff_stationary (d : Input ℝ) (hd : d.disc≠0)
    (B : (ℝ × ℝ) → ℝ × ℝ × ℝ) (C : (ℝ × ℝ × ℝ) → ℝ × ℝ) (p : ℝ × ℝ)
    (smoothB : DifferentiableAt ℝ B p) (smoothC : DifferentiableAt ℝ C (B p))
    (smoothF : DifferentiableAt ℝ (coordPotential d B) p)
    (surface : d.constraint (B p).1 (B p).2.1 (B p).2.2=0)
    (surfaceB : ∀ᶠ q in 𝓝 p, d.constraint (B q).1 (B q).2.1 (B q).2.2=0)
    (left : C (B p)=p)
    (right : ∀ᶠ x in 𝓝 (B p), d.constraint x.1 x.2.1 x.2.2=0 → B (C x)=x) :
    planeField (coordPotential d B) p=0 ↔ d.stationary (B p).1 (B p).2.1 (B p).2.2 := by
  rw [←d.critical_iff hd]
  exact ⟨critical_of_zero_chart d B C p surface smoothC smoothF left right,
    zero_of_critical_chart d B p smoothB smoothF surfaceB⟩
end
end MultiplicationBudget.ARealIndexLocal
