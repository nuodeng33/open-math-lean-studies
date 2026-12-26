module

public import TensorFrontiers.TR10.Cubic.Normalize.Input

/-! Restriction and simultaneous linear maps preserve border-rank upper bounds in every degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic

namespace Compress

variable {d m n r : ℕ}

/-- Use the same list of input coordinates on every leg. -/
def select (row : Fin m → Fin n) (T : Tensor d n) : Tensor d m :=
  fun a => T (row ∘ a)

theorem select_symmetric {T : Tensor d n} (hs : Symmetric T) (row : Fin m → Fin n) :
    Symmetric (select row T) := fun π a => hs π (row ∘ a)

theorem select_border {T : Tensor d n} (hb : Border T r) (row : Fin m → Fin n) :
    Border (select row T) r := by
  obtain ⟨A,hA⟩ := (border_iff _ _).mp hb
  exact (border_iff _ _).mpr ⟨fun t j i k => A t j i (row k),
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mp hA (row ∘ a)⟩

theorem select_symBorder {T : Tensor d n} (hb : SymBorder T r) (row : Fin m → Fin n) :
    SymBorder (select row T) r := by
  obtain ⟨B,hB⟩ := (symBorder_iff _ _).mp hb
  exact (symBorder_iff _ _).mpr ⟨fun t => ((B t).1, fun j k => (B t).2 j (row k)),
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mp hB (row ∘ a)⟩

/-- Simultaneous linear change of coordinates, possibly rectangular. -/
def liftAll (L : Fin n → Fin m → ℂ) (T : Tensor d m) : Tensor d n :=
  fun a => ∑ b, (∏ i, L (a i) (b i)) * T b

theorem liftAll_cont (L : Fin n → Fin m → ℂ) :
    Continuous (liftAll L : Tensor d m → Tensor d n) :=
  continuous_pi fun _ => continuous_finsetSum _ fun _ _ =>
    continuous_const.mul (continuous_apply _)

theorem liftAll_cp (L : Fin n → Fin m → ℂ) (A : Factors d m r) :
    liftAll L (cp A) = cp (fun j i k => L k ⬝ᵥ A j i) := by
  funext a
  simp only [liftAll, cp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold dotProduct
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

theorem liftAll_powers (L : Fin n → Fin m → ℂ) (B : Powers m r) :
    liftAll L (powers d B) = powers d (B.1,fun j k => L k ⬝ᵥ B.2 j) := by
  funext a
  simp only [liftAll, powers, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold dotProduct
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.prod_mul_distrib,mul_left_comm]

theorem liftAll_border {T : Tensor d m} (hb : Border T r) (L : Fin n → Fin m → ℂ) :
    Border (liftAll L T) r := by
  obtain ⟨A,hA⟩ := (border_iff _ _).mp hb
  refine (border_iff _ _).mpr ⟨fun t j i k => L k ⬝ᵥ A t j i, ?_⟩
  exact (((liftAll_cont L).tendsto _).comp hA).congr'
    (Eventually.of_forall fun t => liftAll_cp L (A t))

theorem liftAll_symBorder {T : Tensor d m} (hb : SymBorder T r) (L : Fin n → Fin m → ℂ) :
    SymBorder (liftAll L T) r := by
  obtain ⟨B,hB⟩ := (symBorder_iff _ _).mp hb
  refine (symBorder_iff _ _).mpr ⟨fun t => ((B t).1,fun j k => L k ⬝ᵥ (B t).2 j), ?_⟩
  exact (((liftAll_cont L).tendsto _).comp hB).congr'
    (Eventually.of_forall fun t => liftAll_powers L (B t))

theorem preserves {T : Tensor d n} {row : Fin m → Fin n} {L : Fin n → Fin m → ℂ}
    (h : liftAll L (select row T) = T) :
    (∀ r, Border (select row T) r ↔ Border T r) ∧
    (∀ r, SymBorder (select row T) r ↔ SymBorder T r) := by
  constructor
  · exact fun _ => ⟨fun hb => h ▸ liftAll_border hb L,fun hb => select_border hb row⟩
  exact fun _ => ⟨fun hb => h ▸ liftAll_symBorder hb L,fun hb => select_symBorder hb row⟩

end Compress

end TensorFrontiers.TR10.Cubic
