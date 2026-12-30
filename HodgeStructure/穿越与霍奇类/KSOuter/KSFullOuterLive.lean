import KSFullOuterTrue

namespace KSOuter.Atlas
open KSSeed Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    (F : I → Slot B) (L : Multiplier B)

omit [Fintype I] [DecidableEq I] in
theorem parameterAnalytic (S : Shape I B) (t : Ambient B) :
    ContDiff ℂ ω (S.parameter t) := by
  have k : ContDiff ℂ ω (S.mask (X:=Pair)) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : S.free i
    · simp only [Shape.mask,h,ite_true]
      exact (ContinuousLinearMap.proj i : Ambient B →L[ℂ] Pair).contDiff
    simp only [Shape.mask,h]
    exact contDiff_const
  exact contDiff_const.add ((applyRows S.chart.reverse).contDiff.comp k)

def observed (S : Shape I B) (t x : Ambient B) := project (S.parameter t x)

def holomorphicOn (S : Shape I B) (t : Ambient B) (f : ∀ x, EndFibre F L x) : Prop :=
  ContMDiff 𝓘(ℂ,Ambient B) (𝓘(ℂ,Ambient B).prod 𝓘(ℂ,Op I)) ω
    (fun x => TotalSpace.mk' (Op I) (observed S t x) (f (observed S t x)) :
      Ambient B → TotalSpace (Op I) (EndFibre F L))

def regularOn (S : Shape I B) (t : Ambient B) (G : Base B → Tensor I) : Prop :=
  ContMDiff 𝓘(ℂ,Ambient B) (𝓘(ℂ,Ambient B).prod 𝓘(ℂ,Op I)) ω
    (sectionMap F L G ∘ observed S t)

omit [Fintype I] [DecidableEq I] in
theorem observedAnalytic (S : Shape I B) (t : Ambient B) :
    ContMDiff 𝓘(ℂ,Ambient B) 𝓘(ℂ,Ambient B) ω (observed S t) :=
  projectAnalytic.comp (parameterAnalytic S t).contMDiff

theorem sectionsOn (S : Shape I B) (t : Ambient B)
    (G : Base B → Tensor I) (h : regularOn F L S t G) (w : Ambient B) :
    ContDiffAt ℂ ω (fun z => operator
      (localEnd F L G (observed S t w) (observed S t z))) w := by
  have r := ((contMDiffAt_hom_bundle (sectionMap F L G ∘ observed S t)).mp (h w)).2
  apply r.contDiffAt.congr_of_eventuallyEq
  have c := (observedAnalytic S t).continuous.continuousAt (x:=w)
  filter_upwards [c.eventually ((chart _).open_source.eventually_mem (central _))] with x hx
  exact (inCoordinates F L G hx).symm

theorem sectionsEntire (S : Shape I B) (t : Ambient B)
    (G : Base B → Tensor I) (h : regularOn F L S t G) (i j : Bits I) :
    Differentiable ℂ (fun z => onCover F L G (S.parameter t z) i j) := by
  intro w
  have b (a : Lattice B) :
      ContDiffAt ℂ ω (fun z => operator (total F L a (S.parameter t z+embed (-a)))) w :=
    ((analyticTotal F L a).comp ((parameterAnalytic S t).add contDiff_const)).contDiffAt
  let d := start (S.parameter t w)
  have u := b (-d)
  rw [neg_neg] at u
  have e := (u.clm_comp (sectionsOn F L S t G h w)).clm_comp
    ((analyticTotal F L d).comp (parameterAnalytic S t)).contDiffAt
  have p : ContDiffAt ℂ ω (fun z => operator (onCover F L G (S.parameter t z))) w := by
    apply e.congr_of_eventuallyEq
    filter_upwards [(parameterAnalytic S t).continuous.continuousAt.eventually
       (formula F L G (S.parameter t w))] with z hz
    rw [hz,multiply,multiply]
    rfl
  have k := (p.clm_apply (contDiffAt_const (c:=Pi.single j (1:ℂ)))).differentiableAt (by simp)
  simpa only [eval,Matrix.mulVec_single_one,Matrix.col_apply] using differentiableAt_pi.mp k i

omit [DecidableEq B] in
theorem constantOnImage (G : Base B → Tensor I) (z : Ambient B) (c : ℂ)
    (e : onCover F L G z = c • (1:Tensor I)) :
    G (project z)=c • (1:Tensor I) := by
  have h := natural F L G (start z) z
  rw [first,add_sub_cancel,reads,e,mul_smul_comm,mul_one] at h
  let R := transition F (start z) z
  let V := transition F (-start z) (z+embed (start z))
  have r : R*V = 1 := mul_eq_one_comm.mp (KSOuter.inverse F (start z) z)
  have a : G (project z)*R*V = (c • R)*V :=
    congrArg (fun X => X*V) h
  rwa [mul_assoc,r,mul_one,smul_mul_assoc,r] at a

end
end KSOuter.Atlas