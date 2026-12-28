module

public import StructureCompetition.ProjectionBands.BaryLabels

/-! Closedness and semialgebraicity require only finitely many vertex tests. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

lemma all_closed {A X : Type} [TopologicalSpace X] {P : A → X → Prop}
    (h : ∀ i, IsClosed {x | P i x}) : IsClosed {x | ∀ i, P i x} := by
  rw [show {x | ∀ i, P i x} = ⋂ i, {x | P i x} by ext; simp]
  exact isClosed_iInter h

lemma guard_closed {A : Type} [Fintype A] (i : A) {P : (A → ℝ) → Prop}
    (h : IsClosed {x | P x}) : IsClosed {x | 0 < x i → P x} := by
  rw [show {x | 0 < x i → P x} = {x | x i ≤ (0:ℝ)} ∪ {x | P x} by
    ext; simp [imp_iff_not_or]]
  exact (isClosed_le (continuous_apply i) continuous_const).union h

lemma sum_poly : IsPoly (fun x : V → ℝ => ∑ i, x i) :=
  IsPoly.sum Finset.univ (z := fun i (x : V → ℝ) => x i) fun i _ => (PMap.proj i).scalar

theorem closed (K : Set (V → ℝ)) : IsClosed (carrier K) := by
  have hn : IsClosed {l : Finset V → ℝ | normalized l} := by
    have c : Continuous (fun x : Finset V → ℝ => ∑ i, x i) := by fun_prop
    unfold normalized
    rw [Set.ofPred_and]
    refine IsClosed.inter ?_ (isClosed_eq c continuous_const)
    exact all_closed fun i => isClosed_le continuous_const (continuous_apply i)
  have hc : IsClosed {l : Finset V → ℝ | Nested l} := by
    unfold Nested support
    simp only [Set.mem_ofPred_eq]
    exact all_closed fun i => guard_closed i (all_closed fun j => guard_closed j isClosed_const)
  have ht : IsClosed {l : Finset V → ℝ | ∀ σ ∈ support l, Admits K σ} := by
    unfold support
    simp only [Set.mem_ofPred_eq]
    exact all_closed fun i => guard_closed i isClosed_const
  exact hn.inter (hc.inter ht)

theorem definable (K : Set (V → ℝ)) : Semi (fun x => x ∈ carrier K) := by
  have pr (i : Finset V) : IsPoly (fun x : Finset V → ℝ => x i) := (PMap.proj i).scalar
  have pn : Semi (fun x : Finset V → ℝ => normalized x) :=
    (Semi.all_finite (p := fun (i : Finset V) (x : Finset V → ℝ) => 0 ≤ x i) fun i =>
      (IsPoly.const 0).le (pr i)).and ((sum_poly (V := Finset V)).eq (.const 1))
  have pc : Semi (fun x : Finset V → ℝ => Nested x) := by
    unfold Nested support
    simp only [Set.mem_ofPred_eq]
    exact Semi.all_finite fun i => (pr i).positive.imp
      (Semi.all_finite fun j => (pr j).positive.imp (Semi.const _))
  have pt : Semi (fun x : Finset V → ℝ => ∀ σ ∈ support x, Admits K σ) :=
    Semi.all_finite (p := fun (σ : Finset V) (x : Finset V → ℝ) => 0 < x σ → Admits K σ)
      fun i => (pr i).positive.imp (Semi.const _)
  exact pn.and (pc.and pt)

end Bary

end
end StructureCompetition.ProjectionBands
