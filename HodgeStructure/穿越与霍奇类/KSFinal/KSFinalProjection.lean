import KSFinalEncode
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


theorem project_natural (f : M →ₗ[K] N) (j : ℕ) (a : ExteriorAlgebra K M) :
    ExteriorAlgebra.toExteriorPower K N j (ExteriorAlgebra.map f a) =
    exteriorPower.map j f (ExteriorAlgebra.toExteriorPower K M j a) := by
  induction a using DirectSum.Decomposition.inductionOn fun i => ⋀[K]^i M with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | @homogeneous i x =>
    rw [← exteriorPower.coe_map]
    by_cases h : i = j
    · subst i
      simp only [ExteriorAlgebra.toExteriorPower_coe]
    · rw [ExteriorAlgebra.toExteriorPower_coe_of_ne K N h,
          ExteriorAlgebra.toExteriorPower_coe_of_ne K M h, map_zero]

variable [Invertible (2 : K)]

theorem observe_conj (g : spinGroup Q) (u : M) (j : ℕ) (a : ⋀[K]^j M) :
    observe Q u j (exteriorPower.map j (spinAction g).toLinearMap a) =
      spinConj g (observe Q u j a) := by
  apply LinearMap.ext
  intro x
  have h := observe_transport g u j a (leftAction g⁻¹ x)
  rw [leftAction_inv] at h
  exact h

namespace Frame
variable {n : ℕ} (B : Frame Q n)

def piece (s : Finset (Fin n)) (j : ℕ) :
    Module.End K (even Q) →ₗ[K] ⋀[K]^j M :=
  (ExteriorAlgebra.toExteriorPower K M j).comp ((LinearMap.proj s).comp B.decode)

theorem piece_val (s : Finset (Fin n)) (j : ℕ) (T : Module.End K (even Q)) :
    B.piece s j T = ExteriorAlgebra.toExteriorPower K M j (B.decode T s) := rfl

theorem piece_transport (s : Finset (Fin n)) (j : ℕ) (g : spinGroup Q)
    (T : Module.End K (even Q)) :
    B.piece s j (spinConj g T) =
    exteriorPower.map j (spinAction g).toLinearMap (B.piece s j T) := by
  rw [piece_val,piece_val, B.decode_transport]
  exact project_natural (spinAction g).toLinearMap j (B.decode T s)

def parityIndex (i : Fin n) (j : ℕ) : Finset (Fin n) :=
  if (j : ZMod 2) = 0 then ∅ else {i}

omit [Invertible (2 : K)] in
theorem tail_parity (i : Fin n) (j : ℕ) :
    B.tailWord (parityIndex i j) = rightLetter Q (B.b i.succ) j := by
  by_cases h : (j : ZMod 2) = 0
  · simp [parityIndex, rightLetter, tailWord, letters, h]
  · simp [parityIndex, rightLetter, tailWord, letters, h]

theorem coeff_observe (i : Fin n) (j : ℕ) (a : ⋀[K]^j M) :
    B.coeff (parityIndex i j) (observe Q (B.b i.succ) j a) = embedAlt Q j a := by
  let s₀ := parityIndex i j
  let A := fun s => if s = s₀ then embedAlt Q j a else 0
  have h (x : even Q) :
      (∑ s, A s * x.val * B.tailWord s) = (observe Q (B.b i.succ) j a x).val := by
    rw [Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ _) (fun s _ hs => by simp [A,hs])]
    simp only [A,s₀,ite_eq_left rfl,B.tail_parity,observe_val]
  simpa only [A,s₀,ite_eq_left rfl] using B.coeff_unique h s₀

theorem piece_observe (i : Fin n) (j : ℕ) (a : ⋀[K]^j M) :
    B.piece (parityIndex i j) j (observe Q (B.b i.succ) j a) = a := by
  rw [piece_val,decode_val,B.coeff_observe]
  change ExteriorAlgebra.toExteriorPower K M j
    (equivExterior Q ((equivExterior Q).symm a.val)) = _
  rw [LinearEquiv.apply_symm_apply,ExteriorAlgebra.toExteriorPower_coe]

end Frame
end
end KSFinal
