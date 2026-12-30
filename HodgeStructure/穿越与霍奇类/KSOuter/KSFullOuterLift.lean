import KSFullOuterBundle

namespace KSOuter.Atlas
open KSSeed Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section
variable {I B : Type*} [Fintype I] [DecidableEq I] [Fintype B]
    (F : I → Slot B) (L : Multiplier B)

def localEnd (G : Base B → Tensor I) (i x : Base B) :=
  total F L (change x i x) (chart x x) * G x * total F L (change i x x) (chart i x)

def onCover (G : Base B → Tensor I) (z : Ambient B) :=
  total F L (-start z) (chart (project z) (project z))*G (project z)*total F L (start z) z

theorem reads (G : Base B → Tensor I) (x : Base B) :
    onCover F L G (chart x x) = G x := by
  rw [onCover,returns (central x),fixed,neg_zero,zero,one_mul,mul_one]

theorem natural (G : Base B → Tensor I) (a : Lattice B) (z : Ambient B) :
    onCover F L G (z+embed a)*transition F a z = transition F a z*onCover F L G z := by
  have b := startAdd z a
  have c : -start (z+embed a) = a+(-start z) := by rw [←b];abel
  have d : chart (project z) (project z)+embed (-start z) = z := by
    have k : embed (-start z)+embed (start z) = 0 := by
      rw [←embedAdd,neg_add_cancel,embedZero]
    rw [eq_neg_of_add_eq_zero_left k,first]
    abel
  have p : onCover F L G (z+embed a)*total F L a z = total F L a z*onCover F L G z := by
    rw [onCover,onCover,projectLattice,c,plus,d,mul_assoc,←plus,b]
    simp only [mul_assoc]
  rw [total,mul_smul_comm,smul_mul_assoc] at p
  exact smul_right_injective _ (L.nonzero a z) p

theorem formula (G : Base B → Tensor I) (p : Ambient B) :
    ∀ᶠ z in 𝓝 p, onCover F L G z =
      total F L (-start p) (z+embed (start p)) *
        localEnd F L G (project p) (project z) * total F L (start p) z := by
  filter_upwards [inChart p,startsNear p,near p] with z hz a b
  have d : project z ∈ domain (project p) (project z) := ⟨hz,central _⟩
  have e : -start z = -start p+change (project z) (project p) (project z) := by
    rw [negative d,←a]
    abel
  have t : project z ∈ domain (project z) (project p) := ⟨d.2,d.1⟩
  rw [onCover,e,plus,moving t,add_sub_cancel,←a,plus,localEnd,b]
  simp only [mul_assoc]

scoped instance additive (x : Base B) : IsTopologicalAddGroup ((bundle F L).Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup (Column I))

scoped instance scalar (x : Base B) : ContinuousSMul ℂ ((bundle F L).Fiber x) :=
  inferInstanceAs (ContinuousSMul ℂ (Column I))

abbrev EndFibre (x : Base B) := (bundle F L).Fiber x →L[ℂ] (bundle F L).Fiber x

def sectionMap (G : Base B → Tensor I) (x : Base B) :
    TotalSpace (Op I) (EndFibre F L) := ⟨x,operator (G x)⟩

def isAnalytic (G : Base B → Tensor I) : Prop :=
  ContMDiff 𝓘(ℂ,Ambient B) (𝓘(ℂ,Ambient B).prod 𝓘(ℂ,Op I)) ω (sectionMap F L G)

theorem inCoordinates (G : Base B → Tensor I) {i x : Base B} (h : x ∈ (chart i).source) :
    ContinuousLinearMap.inCoordinates (Column I) (bundle F L).Fiber
      (Column I) (bundle F L).Fiber i x i x (operator (G x)) =
    operator (localEnd F L G i x) := by
  let V := bundle F L
  have a : x ∈ V.baseSet (V.indexAt i) := h
  rw [V.inCoordinates_eq V _ a a,localEnd,multiply,multiply]
  rfl

theorem localAnalytic (G : Base B → Tensor I) (h : isAnalytic F L G) (i : Base B) :
    ContMDiffAt 𝓘(ℂ,Ambient B) 𝓘(ℂ,Op I) ω (fun x => operator (localEnd F L G i x)) i := by
  have u := ((contMDiffAt_hom_bundle (sectionMap F L G)).mp (h i)).2
  apply u.congr_of_eventuallyEq
  filter_upwards [(chart i).open_source.mem_nhds (central i)] with x hx
  exact (inCoordinates F L G hx).symm

theorem entire (G : Base B → Tensor I) (h : isAnalytic F L G) (i j : Bits I) :
    Differentiable ℂ (fun z => onCover F L G z i j) := by
  intro w
  have a : ContDiffAt ℂ ω (fun z => operator (localEnd F L G (project w) (project z))) w :=
    ((localAnalytic F L G h (project w)).comp w (projectAnalytic w)).contDiffAt
  have b : ContDiffAt ℂ ω (fun z => operator (total F L (-start w) (z+embed (start w)))) w :=
    ((analyticTotal F L _).comp (contDiff_id.add contDiff_const)).contDiffAt
  have c := (b.clm_comp a).clm_comp (analyticTotal F L (start w)).contDiffAt
  have r : ContDiffAt ℂ ω (fun z => operator (onCover F L G z)) w := by
    apply c.congr_of_eventuallyEq
    filter_upwards [formula F L G w] with z hz
    rw [hz,multiply,multiply]
  have k := (r.clm_apply (contDiffAt_const (c:=Pi.single j (1:ℂ)))).differentiableAt (by simp)
  have t := differentiableAt_pi.mp k i
  simpa only [eval,Matrix.mulVec_single_one,Matrix.col_apply] using t

end
end KSOuter.Atlas