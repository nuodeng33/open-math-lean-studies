module

public import Histories.Run

/-! Finite polynomial covers and algebraic dependence of more than k observables. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic MvPolynomial
noncomputable section


abbrev ChartRows (k : ℕ) := Fin 33 → Coeff (Fin k)

/-- Dimension is bounded by exhibiting a finite collection of polynomial
maps from real coordinate spaces. Each map has k parameters after padding. -/
def Covered (k : ℕ) (P : Poly → Prop) : Prop :=
  ∃ s : Set (ChartRows k), s.Finite ∧
    ∀ p, P p → ∃ F ∈ s, ∃ u : Fin k → ℝ, ∀ i : Fin 33, vector p i = eval u (F i)

variable {k l r : ℕ} {P Q : Poly → Prop}

theorem Covered.mono (h : Covered k P) (sub : ∀ p, Q p → P p) : Covered k Q := by
  obtain ⟨s,fs,hs⟩ := h
  exact ⟨s,fs,fun p hp => hs p (sub p hp)⟩

theorem Covered.of_chart {α : Type} [Fintype α] (F : Fin 33 → Coeff α)
    (small : Fintype.card α ≤ k)
    (h : ∀ p, P p → ∃ u : α→ℝ, ∀ i : Fin 33, vector p i = eval u (F i)) :
    Covered k P := by
  classical
  let f : α ↪ Fin k := (Fintype.equivFin α).toEmbedding.trans (Fin.castLEEmb small)
  let G : ChartRows k := fun i => rename f (F i)
  refine ⟨{G},Set.finite_singleton _,fun p hp => ?_⟩
  obtain ⟨u,hu⟩ := h p hp
  let v : Fin k → ℝ := Function.extend f u (fun _ => 0)
  have e : v ∘ f = u := _root_.funext (fun i => f.injective.extend_apply u (fun _ => 0) i)
  refine ⟨G,rfl,v,fun i => ?_⟩
  unfold G
  rw [hu,eval_rename,e]

theorem Covered.cases {ι : Type*} [Finite ι] (A : ι → Poly → Prop)
    (part : ∀ j, Covered k (A j)) (h : ∀ p, P p → ∃ j, A j p) : Covered k P := by
  choose s fs hs using part
  refine ⟨⋃ j,s j,Set.finite_iUnion fs,fun p hp => ?_⟩
  obtain ⟨j,hj⟩ := h p hp
  obtain ⟨F,hF,u,hu⟩ := hs j p hj
  exact ⟨F,Set.mem_iUnion.mpr ⟨j,hF⟩,u,hu⟩

theorem Covered.weaken (h : Covered k P) (le : k ≤ l) : Covered l P := by
  obtain ⟨s,fs,hs⟩ := h
  let := fs.to_subtype
  let A (j : s) (p : Poly) := ∃ u : Fin k → ℝ, ∀ i : Fin 33, vector p i = eval u (j.val i)
  refine Covered.cases A (fun j => of_chart j.val (by simpa using le) (fun _ hp => hp)) ?_
  intro p hp
  obtain ⟨F,hF,hu⟩ := hs p hp
  exact ⟨⟨F,hF⟩,hu⟩

theorem Covered.empty (h : ∀ p, ¬P p) : Covered k P :=
  ⟨∅,Set.finite_empty,fun p hp => (h p hp).elim⟩

theorem Covered.of_basis {α : Type} [Fintype α] (bs : Basis α)
    (small : Fintype.card α + (1+bs.length) ≤ k)
    (sub : ∀ p, P p → ∃ u, p ∈ spanList (spec u bs)) :
    Covered k P := by
  refine of_chart (fun i => (finalPoly bs).coeff i.val) ?_ ?_
  · simpa [Out] using small
  intro p hp
  obtain ⟨u,hu⟩ := sub p hp
  obtain ⟨w,ew⟩ := output_reproduces bs u p hu
  exact ⟨w,fun i => by rw [vector,←ew,Polynomial.coeff_map]⟩

/-- Every family of r > k polynomial functions on the outputs obeys
a nonzero polynomial relation, uniformly over all pieces of the cover. -/
theorem Covered.dependence (h : Covered k P) (lt : k < r)
    (obs : Fin r → MvPolynomial (Fin 33) ℝ) :
    ∃ q : MvPolynomial (Fin r) ℝ, q ≠ 0 ∧
      ∀ p, P p → eval (fun i => eval (vector p) (obs i)) q = 0 := by
  classical
  obtain ⟨s,fs,hs⟩ := h
  let := fs.fintype
  choose q hn hz using fun F : s =>
    Dimension.chart_relation lt (fun i => aeval F.val (obs i))
  refine ⟨∏ F : s,q F,Finset.prod_ne_zero_iff.mpr (fun _ _ => hn _),fun p hp => ?_⟩
  obtain ⟨f,hf,u,hu⟩ := hs p hp
  let F : s := ⟨f,hf⟩
  have eq : (fun i => eval (vector p) (obs i)) =
      (fun i => eval u (aeval F.val (obs i))) := by
    funext i
    rw [show vector p=(fun j => eval u (F.val j)) from _root_.funext hu]
    exact (comp_aeval_apply F.val (aeval u) (obs i)).symm
  rw [eq,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ F) (hz F u)

def outputs (P : Poly → Prop) : Set Vec := {v | ∃ p, P p ∧ vector p = v}

/-- A polynomial obstruction extends to the entire Euclidean closure. -/
theorem Covered.obstruction (h : Covered k P) (lt : k < 33) :
    ∃ q : MvPolynomial (Fin 33) ℝ, q ≠ 0 ∧
      ∀ v ∈ closure (outputs P), eval v q = 0 := by
  obtain ⟨q,hn,hz⟩ := h.dependence lt MvPolynomial.X
  refine ⟨q,hn,?_⟩
  have sub : outputs P ⊆ {v | eval v q = 0} := by
    rintro _ ⟨p,hp,rfl⟩
    simpa using hz p hp
  exact fun _ hv => closure_minimal sub (isClosed_eq (continuous_eval q) continuous_const) hv

theorem Covered.no_interior (h : Covered k P) (lt : k < 33) :
    interior (closure (outputs P)) = ∅ := by
  obtain ⟨q,hn,hz⟩ := h.obstruction lt
  apply Set.not_nonempty_iff_eq_empty.mp
  intro he
  exact hn (Dimension.zero_of_vanish_on_open q isOpen_interior he (fun x hx => hz x (interior_subset hx)))

end
end MultiplicationBudget.Histories
