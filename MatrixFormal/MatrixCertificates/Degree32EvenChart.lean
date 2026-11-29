import MatrixCertificates.MultiplicationLocal
import MatrixCertificates.MultiplicationScaling

/-! The five actual product gates in the degree-sixteen chart. The last
coordinate scales the output, allowing arbitrary leading coefficients.
The square Jacobian is taken at seventeen distinct real evaluation points. -/
namespace MultiplicationBudget.Even32
open Chart Filter Topology Polynomial
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def wire {K : Type*} [Add K] [Mul K] (p : Fin 17 → K) (x k : K) : K :=
  let a := x*x
  let c := a*(a+p 3*x)+p 2*a+p 1*x+p 0
  let d := (c+p 4*x)*(a+p 5*x+p 6)+p 7*a+p 8*x+p 9
  let b := p 10+p 11*x+p 12*a
  let e := p 13+p 14*x+p 15*a
  p 16*(d*(c*(d+b)+e))+k

theorem wire_map {K L : Type*} [Add K] [Mul K] [Add L] [Mul L]
    (φ : K→L) (add : ∀a b, φ (a+b)=φ a+φ b) (mul : ∀a b, φ (a*b)=φ a*φ b)
    (p : Fin 17→K) (x k : K) : φ (wire p x k) = wire (φ ∘ p) (φ x) (φ k) := by
  simp only [wire,add,mul,Function.comp_apply]

def origin : Fin 17 → ℤ := ![4,8,8,4,-32,-6,18,-296,464,-80,0,0,0,64,64,32,1]

def jParam (K : Type*) [Ring K] (j i : Fin 17) : Chart.Jet K :=
  ⟨(origin i : K), if i=j then 1 else 0⟩

def jac (K : Type*) [Ring K] : Matrix (Fin 17) (Fin 17) K :=
  fun i j=>(wire (jParam K j) ⟨(i.val : K),0⟩ ⟨256,0⟩).slope

theorem jac_map {K L : Type*} [Ring K] [Ring L] (φ : K→+*L) :
    φ.mapMatrix (jac K) = jac L := by
  ext i j
  have h := wire_map (Chart.mapJet φ)
    (fun a b=>by apply Chart.Jet.mk.injEq .. |>.mpr; exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b=>by
      apply Chart.Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope + a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp) (jParam K j) (⟨(i.val:K),0⟩ : Chart.Jet K) ⟨256,0⟩
  have hp : Chart.mapJet φ ∘ jParam K j = jParam L j := by
    funext k
    by_cases h : k=j <;> simp [Chart.mapJet,jParam,h,Function.comp_apply]
  rw [hp] at h
  simpa [jac,Chart.mapJet] using congrArg Chart.Jet.slope h

abbrev Vec := Fin 17 → ℝ

structure ScalarGerm where
  f : Vec → ℝ
  diff : Vec →L[ℝ] ℝ
  ok : HasStrictFDerivAt f diff 0

noncomputable section

def constant (x : ℝ) : ScalarGerm := ⟨fun _=>x,0,hasStrictFDerivAt_const _ _⟩
instance : Add ScalarGerm := ⟨fun a b=>⟨a.f+b.f,a.diff+b.diff,a.ok.add b.ok⟩⟩
instance : Mul ScalarGerm := ⟨fun a b=>
  ⟨a.f*b.f,a.f 0 • b.diff + b.f 0 • a.diff,a.ok.mul b.ok⟩⟩

def par (i : Fin 17) : ScalarGerm :=
  ⟨fun z=>origin i + z i,ContinuousLinearMap.proj i,by
    simpa only [zero_add] using (hasStrictFDerivAt_const (x:=(0:Vec)) ((origin i):ℝ)).add
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 17 => ℝ) i).hasStrictFDerivAt⟩

def jet (j : Fin 17) (a : ScalarGerm) : Jet ℝ := ⟨a.f 0,a.diff (Pi.single j 1)⟩

private theorem jet_mul (j : Fin 17) (a b : ScalarGerm) : jet j (a*b)=jet j a * jet j b := by
  apply Jet.mk.injEq .. |>.mpr
  refine ⟨rfl,?_⟩
  change a.f 0 * b.diff (Pi.single j 1) + b.f 0 * a.diff (Pi.single j 1) =
    a.f 0 * b.diff (Pi.single j 1) + a.diff (Pi.single j 1) * b.f 0
  ring

def out (i : Fin 17) : ScalarGerm := wire par (constant i.val) (constant 256)
def samples (z : Vec) (i : Fin 17) := (out i).f z
def deriv : Vec →L[ℝ] Vec := ContinuousLinearMap.pi fun i => (out i).diff

theorem sample_jac : LinearMap.toMatrix' (deriv : Vec →ₗ[ℝ] Vec) = jac ℝ := by
  ext i j
  have h := wire_map (jet j) (fun _ _=>rfl) (jet_mul j) par (constant i.val) (constant 256)
  have hp : jet j ∘ par = jParam ℝ j := by
    funext k
    by_cases hk : k=j <;> simp [jet,par,jParam,hk]
  rw [hp] at h
  rw [LinearMap.toMatrix'_apply]
  have eu : (fun k : Fin 17 => if k=j then (1:ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases hk : k=j <;> simp [hk,Pi.single_apply]
  rw [eu]
  exact congrArg Jet.slope h

private theorem lift_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (B : Matrix ι ι ℝ) (C : Matrix ι ι (ZMod 101))
    (hb : (Int.castRingHom ℝ).mapMatrix A = B)
    (hc : (Int.castRingHom (ZMod 101)).mapMatrix A = C) (hu : IsUnit C.det) : B.det ≠ 0 := by
  letI : Fact (1<(101:ℕ)) := ⟨by decide⟩
  have hZ : A.det ≠ 0 := by
    intro hz
    apply hu.ne_zero
    rw [← hc, ← RingHom.map_det, hz,map_zero]
  rw [← hb,← RingHom.map_det]
  change (A.det : ℝ) ≠ 0
  exact_mod_cast hZ

private theorem open_at_surj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : E →L[ℝ] E} (x : E)
    (hd : HasStrictFDerivAt f L x) (surj : Function.Surjective L) :
    Set.range f ∈ 𝓝 (f x) := by
  rw [← hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)]
  exact Filter.mem_map.mpr (Filter.univ_mem' fun t=> ⟨t,rfl⟩)

private theorem surj_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hn : (L : E→ₗ[ℝ]E).det ≠ 0) :
    Function.Surjective L := by
  intro y
  obtain ⟨x,he⟩ := (L.toContinuousLinearEquivOfDetNeZero hn).surjective y
  exact ⟨x,(L.toContinuousLinearEquivOfDetNeZero_apply hn x) ▸ he⟩

private theorem open_coords {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (A : Matrix ι ι ℝ)
    (hd : HasStrictFDerivAt f L 0) (mat : LinearMap.toMatrix' L.toLinearMap = A)
    (h : A.det ≠ 0) : Set.range f ∈ 𝓝 (f 0) := by
  apply open_at_surj 0 hd
  apply surj_det L
  rwa [← LinearMap.det_toMatrix',mat]


theorem open_of_modular (hu : IsUnit (jac (ZMod 101)).det) : Set.range samples ∈ 𝓝 (samples 0) :=
  open_coords samples deriv _ (hasStrictFDerivAt_pi'.mpr fun i=>(out i).ok) sample_jac
    (lift_det (ι:=Fin 17) (jac ℤ) _ _ (jac_map (Int.castRingHom ℝ))
      (jac_map (Int.castRingHom (ZMod 101))) hu)

end
end MultiplicationBudget.Even32
