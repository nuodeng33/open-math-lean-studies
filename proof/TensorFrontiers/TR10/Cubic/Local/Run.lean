module

public import TensorFrontiers.TR10.Cubic.Local.Germs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Put a normalized degeneration over a common valuation ring. The parameter is regular even when the weights have different original poles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]


open scoped Matrix

def contract (T : Cube ι) (x y z : ι → ℂ) :=
  ∑ i, ∑ j, ∑ k, x i * y j * z k * T i j k

def form (w x y z : κ → R) : R :=
  ∑ t, w t * x t * y t * z t

theorem form_swap (w x y z : κ → R) : form w x y z = form w y x z := by
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem form_cycle (w x y z : κ → R) : form w x y z = form w y z x := by
  apply Finset.sum_congr rfl
  intro t _
  ring

structure Run (σ : Place R) (T : Cube ι) (p : κ → ι → ℂ) (c : κ → ℂ) where
  P : Matrix κ ι R
  w : κ → R
  ε : R
  Z : ι → ι → ι → R
  redP : ∀ t i, σ.res (P t i) = p t i
  redw : ∀ t, σ.res (w t) = c t
  redZ : ∀ i j k, σ.res (Z i j k) = T i j k
  small : σ.res ε = 0
  nz : ε ≠ 0
  eqn : ∀ i j k, form w (fun t => P t i) (fun t => P t j) (fun t => P t k) = ε * Z i j k

variable {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

def runOfEscape (s : Escape T p c) : Run standardPart T p c := by
  have le : F ≤ atTop := Ultrafilter.of_le _
  let q (t i) := evalSeq (fun n => s.q n t i)
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp s.qlim t)) i).mono_left le)
  let w (t) := evalSeq (fun n => s.w n t)
    ((tendsto_pi_nhds.mp s.wlim t).mono_left le)
  let Z (i j k) := evalSeq (fun n => (s.ε n)⁻¹ * cubes (s.w n) (s.q n) i j k)
    ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp s.limit i) j) k).mono_left le)
  refine ⟨Matrix.of q,w,evalSeq s.ε (s.small.mono_left le),Z,
    fun t i => lim_eval _ (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp s.qlim t)) i).mono_left le),
    fun t => lim_eval _ ((tendsto_pi_nhds.mp s.wlim t).mono_left le),
    fun i j k => lim_eval _ ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp
      (tendsto_pi_nhds.mp s.limit i) j) k).mono_left le),
    lim_eval _ (s.small.mono_left le),?_,?_⟩
  · intro hz
    have h : (s.ε : K) = ((0 : ℕ → ℂ) : K) := congrArg Subtype.val hz
    obtain ⟨n,hn⟩ := (Germ.coe_eq.mp h).exists
    exact s.nz n hn
  intro i j k
  apply Subtype.ext
  change bounded.subtype (form w (fun t => q t i) (fun t => q t j) (fun t => q t k)) = _
  rw [form,map_sum]
  change (∑ t, (Germ.coeRingHom F (fun n => s.w n t)) * Germ.coeRingHom F (fun n => s.q n t i) *
       Germ.coeRingHom F (fun n => s.q n t j) * Germ.coeRingHom F (fun n => s.q n t k)) =
      Germ.coeRingHom F s.ε * Germ.coeRingHom F (fun n => (s.ε n)⁻¹ * cubes (s.w n) (s.q n) i j k)
  simp only [← map_mul, ← map_sum]
  apply congrArg (Germ.coeRingHom F)
  funext n
  simp [Finset.sum_apply, cubes, tri, s.nz n]

theorem Run.eval (s : Run σ T p c) (x y z : ι → R) :
    ∃ v, form s.w (s.P *ᵥ x) (s.P *ᵥ y) (s.P *ᵥ z) = s.ε * v ∧
      σ.res v = contract T (σ.res ∘ x) (σ.res ∘ y) (σ.res ∘ z) := by
  refine ⟨∑ i, ∑ j, ∑ k, x i * y j * z k * s.Z i j k, ?_, ?_⟩
  · have hv (i j k) :
        s.ε * (x i * y j * z k * s.Z i j k) =
        ∑ t, s.w t * (s.P t i * x i) * (s.P t j * y j) * (s.P t k * z k) := by
      rw [mul_left_comm, ← s.eqn, form, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    simp only [form,mulVec,dotProduct,Finset.mul_sum,hv]
    conv_rhs =>
      arg 2; ext i
      arg 2; ext j
      rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (f := fun i t =>
      ∑ j, ∑ k, s.w t * (s.P t i * x i) * (s.P t j * y j) * (s.P t k * z k))]
    simp only [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t _
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  simp [map_sum, contract, s.redZ]

end TensorFrontiers.TR10.Cubic.Local
