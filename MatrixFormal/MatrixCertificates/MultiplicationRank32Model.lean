import MatrixCertificates.MultiplicationLocal

namespace MultiplicationBudget.Rank32
open Chart Filter Topology
open scoped BigOperators
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

inductive Shape | square16 | product20 | product24 deriving DecidableEq

/-- All three maps use the same initial 2,4,8,12 gates and explicit real
weights. The two final gates are the actual polynomial products in each chart. -/
def wire {K : Type*} [One K] [Add K] [Mul K] (s : Shape) (p : Fin 35→K) (x : K) : K :=
  let a := x*x
  let b := (a+p 0*x)*(a+p 1*x)
  let c := (b+p 2*x+p 3*a)*(b+p 4*x+p 5*a)
  let d := (b+p 6*x+p 7*a)*(c+p 8*x+p 9*a+p 10*b)
  let pair := match s with
    | .square16 =>
      let e := (b+p 11*x+p 12*a)*(d+p 13*x+p 14*a+p 15*b+p 16*c)
      (e, (e+p 17*x+p 18*a+p 19*b+p 20*c+p 21*d)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product20 =>
      let e := (c+p 11*x+p 12*a+p 13*b)*(d+p 14*x+p 15*a+p 16*b+p 17*c)
      (e, (d+p 18*x+p 19*a+p 20*b+p 21*c)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
    | .product24 =>
      let e := (d+p 11*x+p 12*a+p 13*b+p 14*c)*(d+p 15*x+p 16*a+p 17*b+p 18*c)
      (e, (c+p 19*x+p 20*a+p 21*b)*
          (e+p 22*x+p 23*a+p 24*b+p 25*c+p 26*d))
  p 27 + p 28*x + p 29*a + p 30*b + p 31*c + p 32*d + p 33*pair.1 + p 34*pair.2

theorem wire_map {K L : Type*} [One K] [Add K] [Mul K] [One L] [Add L] [Mul L]
    (s : Shape) (φ : K→L) (add : ∀a b, φ (a+b)=φ a+φ b) (mul : ∀a b, φ (a*b)=φ a*φ b)
    (p : Fin 35→K) (x : K) : φ (wire s p x) = wire s (φ ∘ p) (φ x) := by
  cases s <;> simp only [wire,add,mul,Function.comp_apply]

def origin : Fin 35→ℕ :=
  ![18,73,98,9,33,16,64,98,58,61,84,49,27,13,63,4,50,56,78,98,99,1,90,58,35,93,30,76,14,41,4,3,4,84,70]

def chosen (j : Fin 33) : Fin 35 :=
  if h : j.val<29 then ⟨j.val,by omega⟩ else ⟨j.val+2,by omega⟩

def jParam (K : Type*) [Semiring K] (j : Fin 33) (i : Fin 35) : Chart.Jet K :=
  ⟨(origin i : K), if i=chosen j then 1 else 0⟩

def jac (s : Shape) (K : Type*) [Semiring K] : Matrix (Fin 33) (Fin 33) K :=
  fun i j=>(wire s (jParam K j) ⟨(i.val : K),0⟩).slope

theorem jac_map {K L : Type*} [Semiring K] [Semiring L] (s : Shape) (φ : K→+*L) :
    φ.mapMatrix (jac s K) = jac s L := by
  ext i j
  have h := wire_map s (Chart.mapJet φ)
    (fun a b=>by apply Chart.Jet.mk.injEq .. |>.mpr; exact ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b=>by
      apply Chart.Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul φ _ _,?_⟩
      change φ (a.val*b.slope + a.slope*b.val) = φ a.val * φ b.slope + φ a.slope * φ b.val
      simp) (jParam K j) (⟨(i.val:K),0⟩ : Chart.Jet K)
  have hp : Chart.mapJet φ ∘ jParam K j = jParam L j := by
    funext k
    by_cases h : k=chosen j <;> simp [Chart.mapJet,jParam,h,Function.comp_apply]
  rw [hp] at h
  simpa [jac,Chart.mapJet] using congrArg Chart.Jet.slope h

noncomputable section

def inp (i : Fin 35) : R33 →L[ℝ] ℝ :=
  ∑ j : Fin 33, if i = chosen j then ContinuousLinearMap.proj j else 0

theorem inp_single (i : Fin 35) (j : Fin 33) :
    inp i (Pi.single j 1) = if i=chosen j then 1 else 0 := by
  rw [inp,ContinuousLinearMap.sum_apply,Finset.sum_eq_single j]
  · by_cases h : i=chosen j <;> simp [h]
  · intro k _ hk
    by_cases h : i=chosen k <;> simp [h,Pi.single_eq_of_ne hk]
  · simp

def gp (i : Fin 35) : Germ := ⟨fun z=>origin i+inp i z,inp i, by
  simpa only [zero_add] using (hasStrictFDerivAt_const (x :=(0:R33)) ((origin i:ℕ):ℝ)).add
    (inp i).hasStrictFDerivAt⟩

def out (s : Shape) (i : Fin 33) : Germ := wire s gp (cst i.val)
def samples (s : Shape) := germMap (out s)

theorem sample_jac (s : Shape) :
    LinearMap.toMatrix' (germD (out s) : R33 →ₗ[ℝ] R33) = jac s ℝ := by
  ext i j
  have h := wire_map s (readJet j) (readJet_add j) (readJet_mul j) gp (cst i.val)
  have hp : readJet j ∘ gp = jParam ℝ j := by
    funext k
    simp [readJet,gp,jParam,inp_single]
  rw [hp] at h
  rw [LinearMap.toMatrix'_apply]
  have eu : (fun k : Fin 33 => if k=j then (1:ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases hk : k=j <;> simp [hk,Pi.single_apply]
  rw [eu] at *
  change ((out s i).diff) (Pi.single j 1) = (wire s (jParam ℝ j) ⟨(i.val:ℝ),0⟩).slope
  have ec : readJet j (cst (i.val:ℝ)) = ⟨(i.val:ℝ),0⟩ := rfl
  rw [ec] at h
  exact congrArg Chart.Jet.slope h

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

private theorem germ_deriv (g : Fin 33 → Germ) :
    HasStrictFDerivAt (germMap g) (germD g) 0 :=
  hasStrictFDerivAt_pi'.mpr fun i => (g i).ok

theorem open_of_modular (s : Shape) (hu : IsUnit (jac s (ZMod 101)).det) :
    Set.range (samples s) ∈ 𝓝 (samples s 0) :=
  open_coords (samples s) (germD (out s)) _ (germ_deriv (out s)) (sample_jac s)
    (lift_det (ι:=Fin 33) (jac s ℤ) _ _ (jac_map s (Int.castRingHom ℝ))
      (jac_map s (Int.castRingHom (ZMod 101))) hu)

end
end MultiplicationBudget.Rank32
