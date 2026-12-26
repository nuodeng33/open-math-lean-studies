module

public import TensorFrontiers.TR10.Model
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Normed.Group.Constructions

/-! The pointwise rank question reduces to finitely many tests per format. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10


variable {d n r : ℕ}

theorem powers_symmetric (d : ℕ) (B : Powers n r) : Symmetric (powers d B) := by
  intro π a
  apply Finset.sum_congr rfl
  intro j _
  rw [show (∏ i, B.2 j ((a ∘ π) i)) = ∏ i, B.2 j (a i) from
    Equiv.prod_comp π (fun i => B.2 j (a i))]

theorem SymBorder.symmetric {T : Tensor d n} (h : SymBorder T r) : Symmetric T := by
  obtain ⟨B, hb⟩ := (symBorder_iff T r).mp h
  intro π a
  have hc := tendsto_pi_nhds.mp hb
  apply tendsto_nhds_unique (hc (a ∘ π))
  exact (hc a).congr' (Eventually.of_forall fun t => (powers_symmetric d (B t) π a).symm)

theorem powers_as_cp (hd : 0 < d) (B : Powers n r) :
    ∃ A : Factors d n r, cp A = powers d B := by
  let i₀ : Fin d := ⟨0,hd⟩
  let A : Factors d n r := fun j i k => (if i = i₀ then B.1 j else 1) * B.2 j k
  refine ⟨A, ?_⟩
  funext a
  simp only [cp, powers, A, Finset.prod_mul_distrib]
  simp

theorem SymBorder.border (hd : 0 < d) {T : Tensor d n} (h : SymBorder T r) : Border T r := by
  apply closure_mono _ h
  rintro _ ⟨B,rfl⟩
  exact powers_as_cp hd B

theorem SymBorder.succ {T : Tensor d n} (h : SymBorder T r) : SymBorder T (r+1) := by
  apply closure_mono _ h
  rintro _ ⟨B,rfl⟩
  refine ⟨(Fin.cons 0 B.1,Fin.cons 0 B.2), ?_⟩
  funext a
  simp [powers, Fin.sum_univ_succ]

theorem SymBorder.mono {T : Tensor d n} {s : ℕ} (h : SymBorder T r) (hrs : r ≤ s) :
    SymBorder T s := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem coordinate_expansion (hd : 0 < d) (T : Tensor d n) :
    Border T (Fintype.card (Word d n)) := by
  let i₀ : Fin d := ⟨0,hd⟩
  let e := (Fintype.equivFin (Word d n)).symm
  let row (b : Word d n) (i : Fin d) (l : Fin n) : ℂ :=
    (if i = i₀ then T b else 1) * (if b i = l then 1 else 0)
  refine subset_closure ⟨fun j => row (e j), ?_⟩
  funext a
  change ∑ j, (∏ i, row (e j) i (a i)) = T a
  rw [e.sum_comp ( fun b => ∏ i, row b i (a i))]
  rw [Finset.sum_eq_single a]
  · simp [row]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [row,hi])
  · simp

/-- Equality of the two border ranks, phrased as equality of their
sublevel predicates at *every* rank, including rank zero. -/
def Comon (d n : ℕ) : Prop :=
  ∀ T : Tensor d n, Symmetric T → ∀ r : ℕ, Border T r ↔ SymBorder T r

theorem comon_finite (hd : 0 < d) :
    Comon d n ↔ ∀ r ≤ Fintype.card (Word d n),
      ∀ T : Tensor d n, Symmetric T → Border T r → SymBorder T r := by
  refine ⟨fun h r _ T hT => (h T hT r).mp, ?_⟩
  intro h T hT r
  refine ⟨fun hB => ?_, SymBorder.border hd⟩
  rcases le_total r (Fintype.card (Word d n)) with hle|hle
  · exact h r hle T hT hB
  exact (h _ le_rfl T hT (coordinate_expansion hd T)).mono hle

end TensorFrontiers.TR10
