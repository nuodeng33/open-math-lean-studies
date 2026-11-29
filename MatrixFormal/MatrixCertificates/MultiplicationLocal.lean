import MatrixCertificates.MultiplicationChart
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

set_option maxRecDepth 6000
namespace MultiplicationBudget.Chart

open Filter Topology
open scoped BigOperators
abbrev R33 := Fin 33 → ℝ

/-- A scalar function with its verified strict derivative at the zero offset. -/
structure Germ where
  f : R33 → ℝ
  diff : R33 →L[ℝ] ℝ
  ok : HasStrictFDerivAt f diff 0

noncomputable section

def cst (x : ℝ) : Germ := ⟨fun _ => x,0,hasStrictFDerivAt_const _ _⟩

instance : One Germ := ⟨cst 1⟩
instance : Add Germ := ⟨fun a b => ⟨a.f+b.f,a.diff+b.diff,a.ok.add b.ok⟩⟩
instance : Mul Germ := ⟨fun a b =>
  ⟨a.f*b.f, a.f 0 • b.diff + b.f 0 • a.diff, a.ok.mul b.ok⟩⟩

def inputD (i : Fin 34) : R33 →L[ℝ] ℝ :=
  ∑ j : Fin 33, if i = active j then ContinuousLinearMap.proj j else 0

theorem inputD_single (i : Fin 34) (j : Fin 33) :
    inputD i (Pi.single j 1) = if i = active j then 1 else 0 := by
  rw [inputD,ContinuousLinearMap.sum_apply,Finset.sum_eq_single j]
  · by_cases h : i = active j <;> simp [h]
  · intro k _ hk
    by_cases h : i = active k <;> simp [h,Pi.single_eq_of_ne hk]
  · simp

def pGerm (i : Fin 34) : Germ :=
  ⟨fun z => point i + inputD i z, inputD i, by
    simpa only [zero_add] using (hasStrictFDerivAt_const (x := (0 : R33)) ((point i : ℕ) : ℝ)).add
      (inputD i).hasStrictFDerivAt⟩

def readJet (j : Fin 33) (f : Germ) : Jet ℝ := ⟨f.f 0,f.diff (Pi.single j 1)⟩

theorem readJet_add (j : Fin 33) (a b : Germ) :
    readJet j (a+b) = readJet j a + readJet j b := by rfl

theorem readJet_mul (j : Fin 33) (a b : Germ) :
    readJet j (a*b) = readJet j a * readJet j b := by
  apply Jet.mk.injEq .. |>.mpr
  refine ⟨rfl,?_⟩
  change a.f 0 * b.diff (Pi.single j 1) + b.f 0 * a.diff (Pi.single j 1) =
    a.f 0 * b.diff (Pi.single j 1) + a.diff (Pi.single j 1) * b.f 0
  ring

def outGerm (i : Fin 33) : Germ := circuit pGerm (cst i.val)
def germMap (g : Fin 33 → Germ) (z : R33) (i : Fin 33) := (g i).f z
def sampleMap := germMap outGerm
def germD (g : Fin 33 → Germ) : R33 →L[ℝ] R33 := ContinuousLinearMap.pi fun i => (g i).diff
def sampleD := germD outGerm

theorem sampleD_matrix :
    LinearMap.toMatrix' (sampleD : R33 →ₗ[ℝ] R33) = sampleJac ℝ := by
  ext i j
  have h := circuit_map (readJet j) (readJet_add j) (readJet_mul j) pGerm (cst i.val)
  have par : readJet j ∘ pGerm = paramJet ℝ j := by
    funext k
    simp [readJet, pGerm, paramJet, inputD_single]
  rw [par] at h
  rw [LinearMap.toMatrix'_apply]
  have eu : (fun k : Fin 33 => if k = j then (1 : ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases hk : k = j <;> simp [hk,Pi.single_apply]
  rw [eu]
  change (outGerm i).diff (Pi.single j 1) = (circuit (paramJet ℝ j) ⟨(i.val : ℝ),0⟩).slope
  have ec : readJet j (cst (i.val : ℝ)) = ⟨(i.val : ℝ),0⟩ := rfl
  rw [ec] at h
  exact congrArg Jet.slope h

private theorem open_of_surj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : E →L[ℝ] E} (x : E)
    (hf : HasStrictFDerivAt f L x) (hs : Function.Surjective L) :
    Set.range f ∈ 𝓝 (f x) := by
  rw [← hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)]
  exact Filter.mem_map.mpr (Filter.univ_mem' fun t => ⟨t,rfl⟩)

private theorem surj_of_det_ne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (hx : (L : E →ₗ[ℝ] E).det ≠ 0) :
    Function.Surjective L := by
  intro y
  obtain ⟨x, hx'⟩ := (L.toContinuousLinearEquivOfDetNeZero hx).surjective y
  exact ⟨x, (L.toContinuousLinearEquivOfDetNeZero_apply hx x) ▸ hx'⟩

private theorem coordinate_open {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (L : (ι → ℝ) →L[ℝ] (ι → ℝ)) (A : Matrix ι ι ℝ)
    (der : HasStrictFDerivAt f L 0) (mat : LinearMap.toMatrix' L.toLinearMap = A)
    (ok : A.det ≠ 0) : Set.range f ∈ 𝓝 (f 0) := by
  apply open_of_surj 0 der
  apply surj_of_det_ne L
  rwa [← LinearMap.det_toMatrix',mat]

private theorem germ_deriv (g : Fin 33 → Germ) :
    HasStrictFDerivAt (germMap g) (germD g) 0 :=
  hasStrictFDerivAt_pi'.mpr fun i => (g i).ok

theorem sample_range_nhds (hdet : (sampleJac ℝ).det ≠ 0) :
    Set.range sampleMap ∈ 𝓝 (sampleMap 0) :=
  coordinate_open sampleMap sampleD (sampleJac ℝ) (germ_deriv outGerm) sampleD_matrix hdet

end
end MultiplicationBudget.Chart
