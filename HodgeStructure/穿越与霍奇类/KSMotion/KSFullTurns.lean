import KSFullOriented
namespace KSClifford.System
open Filter Topology
noncomputable section
variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I]
variable (F : System ℝ I N)

abbrev Rays (I : Type*) :=
  (I → ℝ) × (I → ℝ) × (I → ℝ) × (I → ℝ) × (I → ℝ)

def rays (a q x y : I → ℝ) : Rays I :=
    (F.normalRay a q x, F.swappedRay a q x,
     F.swappedRay x y a,F.normalRay x y a,F.tilt a x)

/-- Starting at (q,a) with positive normal near p, a rotation
takes the frame to (a,tilt). After changing its normal again, one
further rotation reaches the target. Rays need not be unit. -/
def turns (a q x y : I → ℝ) :=
  let n := F.normalRay a q x
  let u := F.swappedRay a q x
  let v := F.swappedRay x y a
  let r := F.normalRay x y a
  let z := F.tilt a x
  F.orthogonalTriple q a n ∧ F.orthogonalTriple a z u ∧
  F.orthogonalTriple a z v ∧ F.orthogonalTriple x y r ∧
  sameOrientation q a n a z u ∧ sameOrientation x y r a z v

theorem makeTurns (a q x y : I → ℝ) (haq : F.orthonormal a q) (hxy : F.orthonormal x y)
    (h1 : 0 < F.gap a q x) (h2 : 0 < F.gap x y a) : F.turns a q x y := by
  obtain ⟨p,r⟩ := F.normals _ _ _ haq hxy.1 h1
  obtain ⟨s,t⟩ := F.normals _ _ _ hxy haq.1 h2
  have h : 0 < 1-F.dot a x^2 := by
    unfold gap at h1
    nlinarith [sq_nonneg (F.dot q x)]
  have hqa : F.orthonormal q a := ⟨haq.2.1,haq.1,(F.dot_swap _ _).trans haq.2.2⟩
  exact ⟨F.rawFrame hqa ⟨p.2.1,p.1,p.2.2⟩, F.tiltFrame haq.1 hxy.1 h r,
      F.tiltFrame haq.1 hxy.1 h ⟨t.2.1,t.1,t.2.2⟩,F.rawFrame hxy s,
      F.moveIncoming a q x h,F.moveOutgoing a x y h⟩

theorem continuousRays (a q : I → ℝ) (s : (I → ℝ) × (I → ℝ)) :
    ContinuousAt (fun z => F.rays a q z.1 z.2) s := by
  have h₁ := F.rayContinuous (s:=s) (f:=fun _ => a) (g:=fun _ => q) (h:=Prod.fst)
      continuousAt_const continuousAt_const continuous_fst.continuousAt
  have h₂ := F.rayContinuous (s:=s) (f:=Prod.fst) (g:=Prod.snd) (h:=fun _ => a)
      continuous_fst.continuousAt continuous_snd.continuousAt continuousAt_const
  have h₃ : ContinuousAt (fun z => F.tilt a z.1) s := by
    have h := F.continuousDot (s:=s) (f:=fun _ => a) (g:=Prod.fst)
      continuousAt_const continuous_fst.continuousAt
    unfold tilt
    fun_prop
  exact h₁.1.prodMk (h₁.2.prodMk (h₂.2.prodMk (h₂.1.prodMk h₃)))

theorem openTurns (p q a : I → ℝ) (hpq : F.orthonormal p q) (ha : F.dot a a = 1)
    (hp : F.dot p a = 0) (hq : F.dot q a = 0) (V : Set (Rays I))
    (hv : V ∈ 𝓝 (p,q,q,a,p)) :
    ∃ U ∈ 𝓝 (p,q), ∀ x y, (x,y) ∈ U → F.orthonormal x y →
      F.rays a q x y ∈ V ∧ F.turns a q x y := by
  have ap : F.dot a p = 0 := (F.dot_swap _ _).trans hp
  have qp : F.dot q p = 0 := (F.dot_swap _ _).trans hpq.2.2
  have aq : F.orthonormal a q := ⟨ha,hpq.2.1,(F.dot_swap _ _).trans hq⟩
  obtain ⟨r1,s1,k1⟩ := F.ray_center a q p ap qp
  obtain ⟨r2,s2,k2⟩ := F.ray_center p q a hp hq
  have h₀ : F.rays a q p q = (p,q,q,a,p) := by
    rw [rays,r1,s1,r2,s2,tilt,ap,zero_smul,sub_zero]
  have h₁ := F.continuousGap (s:=(p,q)) (f:=fun _ => a) (g:=fun _ => q) (h:=Prod.fst)
      continuousAt_const continuousAt_const continuous_fst.continuousAt
  have h₂ := F.continuousGap (s:=(p,q)) (f:=Prod.fst) (g:=Prod.snd) (h:=fun _ => a)
      continuous_fst.continuousAt continuous_snd.continuousAt continuousAt_const
  have v1 : ∀ᶠ z in 𝓝 (p,q), 0 < F.gap a q z.1 :=
    h₁.eventually (lt_mem_nhds (by simp [k1]))
  have v2 : ∀ᶠ z in 𝓝 (p,q), 0 < F.gap z.1 z.2 a :=
    h₂.eventually (lt_mem_nhds (by simp [k2]))
  rw [←h₀] at hv
  have v3 : ∀ᶠ z in 𝓝 (p,q), F.rays a q z.1 z.2 ∈ V :=
    (F.continuousRays a q _).preimage_mem_nhds hv
  refine ⟨{z | F.rays a q z.1 z.2 ∈ V ∧ 0 < F.gap a q z.1 ∧ 0 < F.gap z.1 z.2 a},
           v3.and (v1.and v2),?_⟩
  intro x y hU hxy
  exact ⟨hU.1,F.makeTurns a q x y aq hxy hU.2.1 hU.2.2⟩

end
end KSClifford.System
