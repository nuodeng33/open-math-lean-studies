module

public import TensorFrontiers.TR19.Reduction.Family
public import TensorFrontiers.TR19.Reduction.Unary
public import TensorFrontiers.TR19.Reduction.Choose
public import TensorFrontiers.TR19.Pairing

/-! Use the paired fourth-order extremizer at the output of a norm-preserving map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

open Extension

/-- For the converse construction it is enough to know that a matched
pair of k-dimensional arguments attains the four-mode bound. -/
theorem family_of_triple (hk : 0 < k) (hp : Odd p)
    (h : tau ![k,p,p] = 1 / Real.sqrt (allowance k p)) :
    ∃ M : Fin k → Family k p, ∀ u : V k, vecSq u = 1 →
      Tight (∑ i, u i • M i) := by
  have h4 := tau_odd_pair_of_hrAdmissible k k p hk le_rfl hp
    ((tau_odd_iff_neighbor k p hk hp).mp h)
  have hL : ∀ a ∈ [k], 0 < a := by simpa using hk
  have ht : TightPrefix [k] k p := by
    apply (tightPrefix_iff [k] hL hk hp).mpr
    rw [List.prod_cons,List.prod_nil,mul_one]
    exact h4
  obtain ⟨A,hA⟩ := ht
  let y : Inputs (shape []) := fun i => Fin.elim0 i
  have hy : unitInputs (shape []) y := fun i => Fin.elim0 i
  refine ⟨fun i => value (shape []) (rows k (shape []) A i) y, ?_⟩
  intro u hu
  have he := value_cons (n := shape []) (a := k) A u y
  exact (congrArg Tight he).mp (hA _ ((unit_args k (shape []) _ _).mpr ⟨hu,hy⟩))

theorem value_compose {n : Fin d → ℕ}
    (f : Index n → V k) (M : Fin k → Family k p) (x : Inputs n) :
    value n (fun i => ∑ j, f i j • M j) x = ∑ j, value n f x j • M j := by
  simp only [value,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum,Finset.sum_smul,
    smul_eq_mul,smul_smul]
  rw [Finset.sum_comm]

theorem compose_map {L : List ℕ} (hk : 0 < k) (hp : Odd p)
    (ht : tau ![k,p,p] = 1 / Real.sqrt (allowance k p))
    (hf : Preserves L k) : TightPrefix L k p := by
  obtain ⟨f,hf⟩ := hf
  obtain ⟨M,hM⟩ := family_of_triple hk hp ht
  refine ⟨fun i => ∑ j, f i j • M j, fun x hx => ?_⟩
  rw [value_compose]
  exact hM _ (hf x hx)

theorem separate {L : List ℕ} (hL : ∀ i ∈ L, 0 < i) (hk : 0 < k) (hp : Odd p)
    (h : TightPrefix L k p) :
    tau ![k,p,p] = 1 / Real.sqrt (allowance k p) ∧ Preserves L k := by
  obtain ⟨A,hA⟩ := h
  constructor
  · obtain ⟨x,hx⟩ := unitInputs_nonempty (shape L) (shape_pos hL)
    have he := hA x hx
    exact le_antisymm (Square.tau_upper hk hp.pos (limit_pos k hp.pos) he.1 he.2)
      (tau_odd_lower k p hk hp)
  · obtain ⟨f,hf⟩ := lifted L hL hk hp hA
    exact ⟨f, fun x hx => (hf x hx).1⟩

end Reduction

end TensorFrontiers.TR19
