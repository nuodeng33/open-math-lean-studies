module

public import CutRanks.Dimension

@[expose] public section
namespace MultiplicationBudget.CutRanks
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit
open Submodule

variable {K : Type} [Field K] [CharZero K] {V : Space K} {p f g : K[X]} {l N : ℕ}

/-- A multiplier at a slot acts on the variation of the entire input
polynomial. Multipliers themselves are kept at their base values. -/
def response (R v : Fin N → K[X]) (d : Diff K) : K[X] :=
  ∑ i, R i * vary d (v i)

def responseMap (R v : Fin N → K[X]) : Diff K →ₗ[K] K[X] where
  toFun := response R v
  map_add' d e := by
    have eq (p : K[X]) : vary (d+e) p = vary d p + vary e p := (atPoly p).map_add d e
    simp only [response,eq,mul_add,Finset.sum_add_distrib]
  map_smul' c d := by
    have eq (p : K[X]) : vary (c • d) p = c • vary d p := (atPoly p).map_smul c d
    simp only [response,eq,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

def prepend (x y : K[X]) (u : Fin N → K[X]) : Fin (N+2) → K[X] :=
  Fin.cons x (Fin.cons y u)

def pull (R : Fin N → K[X]) (c : Fin N → K) := ∑ i, c i • R i

lemma response_expand (R v w : Fin N → K[X]) (c : Fin N → K)
    (hw : ∀ i, v i = w i + c i • (f*g)) (d : Diff K) :
    response R v d =
      response (prepend (pull R c*g) (pull R c*f) R) (prepend f g w) d +
      ∑ i, d (c i) • (R i * (f*g)) := by
  simp only [response,prepend,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp only [pull,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hw,vary_add,vary_smul,vary_mul]
  simp only [smul_eq_C_mul]
  ring

/-- l suffix gates have 2l input slots and one linear readout.
Variations on the suffix-internal edges span at most l² directions. -/
structure Sweep (l : ℕ) (V : Space K) (p : K[X]) : Prop where
  data : ∃ R v : Fin (2*l+1) → K[X], (∀ i, v i ∈ V) ∧
    ∃ E : Space K, Bound E (l^2) ∧ ∀ d : Diff K, vary d p - response R v d ∈ E

theorem finish (hp : p ∈ V) : Sweep 0 V p := by
  refine ⟨fun _ => 1,fun _ => p,fun _ => hp,⊥,⟨inferInstance,by simp⟩,?_⟩
  intro d
  simp [response]

theorem pull_gate (hf : f ∈ V) (hg : g ∈ V) (h : Sweep l (adjoin V (f*g)) p) :
    Sweep (l+1) V p := by
  obtain ⟨R,v,hv,E,rank,he⟩ := h.data
  choose w hw c eq using fun i => split_mem (hv i)
  let A := fun i => R i * (f*g)
  let F := span K (Set.range A)
  have bound : Bound (E ⊔ F) ((l+1)^2) :=
    (rank.sup (columns A)).weaken (by rw [Fintype.card_fin];nlinarith)
  refine ⟨prepend (pull R c*g) (pull R c*f) R,prepend f g w,?_,E ⊔ F,bound,?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => exact hf
    | succ j =>
      induction j using Fin.cases with
      | zero => exact hg
      | succ k => simpa [prepend] using hw k
  intro d
  have err : ∑ i, d (c i) • (R i * (f*g)) ∈ F := by
    exact F.sum_mem fun i _ => F.smul_mem _ (subset_span (Set.mem_range_self i))
  refine Submodule.mem_sup.mpr ⟨_,he d,_,err,?_⟩
  rw [response_expand R v w c eq d]
  abel

end
end MultiplicationBudget.CutRanks
