module

public import OrderedB.Raw

/-! The two integer source points and the Jacobian of the full ordered circuit sampled at 0 through 32. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

def point (restricted : Bool) : Slots ℤ :=
  if restricted then
    ![0,2,-1,-2,-2,1,0,0,1,-5,2,0,0,-1,2,-2,-1,0,-1,-1,1,-2,-2,-1,-1,-2,1,2,2,2,2,-2,1]
  else
    ![0,2,-1,-2,-2,1,0,0,1,-2,0,0,0,-1,2,-2,-1,0,-1,-1,1,-2,-2,-1,-1,-2,1,2,2,2,2,-2,1]

def jparam (b : Bool) (K : Type*) [Ring K] (j : Fin 33) (i : Fin 33) : Jet K :=
  ⟨(point b i : K), if i = j then 1 else 0⟩

def sampleJac (b : Bool) (K : Type*) [Ring K] : Matrix (Fin 33) (Fin 33) K :=
  fun i j => (program (jparam b K j) ⟨0,0⟩ ⟨1,0⟩ ⟨i.val,0⟩).slope

theorem sample_map {K L : Type*} [Ring K] [Ring L] (b : Bool) (f : K →+* L) :
    f.mapMatrix (sampleJac b K) = sampleJac b L := by
  ext i j
  have h := program_map (mapJet f)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      exact ⟨map_add f _ _,map_add f _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      refine ⟨map_mul f _ _,?_⟩
      change f (a.val*b.slope + a.slope*b.val) = f a.val * f b.slope + f a.slope * f b.val
      simp)
    (jparam b K j) ⟨0,0⟩ ⟨1,0⟩ ⟨(i.val:K),0⟩
  have hp : mapJet f ∘ jparam b K j = jparam b L j := by
    funext k
    by_cases h : k=j <;> simp [mapJet,jparam,h,Function.comp_apply]
  rw [hp] at h
  simpa only [sampleJac,mapJet,map_natCast,map_zero,map_one] using! congrArg Jet.slope h

def params (b : Bool) (i : Fin 33) : Germ :=
  let A := (ContinuousLinearMap.proj i : R33 →L[ℝ] ℝ)
  ⟨fun z => (point b i:ℝ) + A z,A,by
    simpa only [zero_add] using!
      (hasStrictFDerivAt_const (𝕜 := ℝ) (x := (0:R33)) (point b i:ℝ)).fun_add A.hasStrictFDerivAt⟩

def out (b : Bool) (i : Fin 33) := program (params b) (cst 0) (cst 1) (cst i.val)

theorem sample_matrix (b : Bool) :
    LinearMap.toMatrix' (germD (out b)).toLinearMap = sampleJac b ℝ := by
  ext i j
  have h := program_map (readJet j) (readJet_add j) (readJet_mul j)
    (params b) (cst 0) (cst 1) (cst i.val)
  have hp : readJet j ∘ params b = jparam b ℝ j := by
    funext k
    by_cases h : k=j <;> simp [readJet,params,jparam,h]
  rw [hp] at h
  rw [LinearMap.toMatrix'_apply]
  exact congrArg Jet.slope h

end
end MultiplicationBudget.OrderedB
