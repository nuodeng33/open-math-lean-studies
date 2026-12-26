import Variations.TangentCut
import CutRanks.Ranks
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! Chapter 5, cut rank. Separate the final linear readout from the two
input slots of each subsequent multiplication. Trace constructors give
the chain rule explicitly, retaining every later use of each slot. -/

open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.CutRanks
open MultiplicationBudget.Variations
open Module Submodule

namespace MultiplicationBudget.SlotResponse
noncomputable section
set_option maxHeartbeats 1200000

inductive Trace {K : Type} [Field K] (p : K[X]) :
    Space K → (l : ℕ) → (Fin (2*l+1) → K[X]) → (Fin (2*l+1) → K[X]) → Prop where
  | finish {V : Space K} (hp : p∈V) : Trace p V 0 (fun _ => 1) (fun _ => p)
  | gate {V : Space K} {l : ℕ} {f g : K[X]} {R v w : Fin (2*l+1) → K[X]}
      {c : Fin (2*l+1) → K}
      (left : f∈V) (right : g∈V) (next : Trace p (adjoin V (f*g)) l R v)
      (old : ∀ i, w i∈V) (split : ∀ i, v i = w i + c i • (f*g)) :
      Trace p V (l+1) (prepend (pull R c*g) (pull R c*f) R) (prepend f g w)

variable {K : Type} [Field K] {V : Space K} {p : K[X]} {l k b r a : ℕ}
  {R v : Fin (2*l+1) → K[X]}

lemma Trace.slots (t : Trace p V l R v) : ∀ i, v i∈V := by
  cases t with
  | finish hp => exact fun _ => hp
  | gate left right _ old _ =>
    intro i
    induction i using Fin.cases with
    | zero => exact left
    | succ j =>
      induction j using Fin.cases with
      | zero => exact right
      | succ u => simpa only [prepend,Fin.cons_succ] using old u

def slots (R : Fin (2*l+1) → K[X]) : Space K :=
  span K (Set.range (fun i : Fin (2*l) => R i.castSucc))

lemma slots_le (R : Fin (2*l+1) → K[X]) : slots R ≤ span K (Set.range R) := by
  apply span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.castSucc,rfl⟩

lemma readout_one (R : Fin (2*l+1) → K[X]) :
    finrank K (span K (Set.range R)) ≤ finrank K (slots R)+1 := by
  have sub : span K (Set.range R) ≤ slots R ⊔ span K {R (Fin.last (2*l))} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    induction i using Fin.lastCases with
    | last => exact (le_sup_right : span K {R (Fin.last (2*l))} ≤ _) (subset_span (Set.mem_singleton _))
    | cast j => exact (le_sup_left : slots R ≤ _) (subset_span (Set.mem_range_self j))
  have base := (columns (fun i : Fin (2*l) => R i.castSucc)).sharp
  exact ((base.sup (one_column _)).mono sub).le

abbrev highQuotient (V U : Space K) (r : ℕ) :=
  ↥(V*U ⊔ low K r) ⧸ (low K r).comap (V*U ⊔ low K r).subtype

private lemma projected {S E : Space K} {c : ℕ} (cut : Cut k l r c V S E)
    (sub : slots R ≤ S) : finrank K (highQuotient V (slots R) r)+r+c ≤ totalCost (k+l) := by
  let B := V*slots R ⊔ low K r
  have incl : B ≤ V*S ⊔ low K r := by
    apply sup_le_sup _ le_rfl
    exact Submodule.mul_le.mpr fun _ hv _ hu => Submodule.mul_mem_mul hv (sub hu)
  have finite := ((cut.left.mul cut.right).sup (low_bound K r)).finite
  have small : FiniteDimensional K B := Module.Finite.of_injective
    (Submodule.inclusion incl) (Submodule.inclusion_injective incl)
  have add := ((low K r).comap B.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (show low K r ≤ B from le_sup_right)).finrank_eq,low_dim] at add
  have le := Submodule.finrank_mono incl
  have := cut.combined
  change finrank K (highQuotient V (slots R) r) + (r+1) = finrank K B at add
  omega

variable [CharZero K] {P : Route K}

omit [CharZero K] in
lemma trace_exists (h : P.Valid b (k+l)) (hit : p∈P.V (k+l)) :
    ∃ R v, Trace p (P.V k) l R v := by
  induction l generalizing k with
  | zero => exact ⟨_,_,.finish hit⟩
  | succ l ih =>
    rw [show k+(l+1)=(k+1)+l by omega] at h hit
    obtain ⟨R,v,tail⟩ := ih h hit
    have g := h.gate k (by omega)
    rw [g.next] at tail
    choose w hw c eq using fun i => split_mem (tail.slots i)
    exact ⟨_,_,.gate g.left g.right tail hw eq⟩

lemma Trace.variations (t : Trace p V l R v) :
    ∃ E : Space K, Bound E (l^2) ∧ ∀ d : Diff K, vary d p - response R v d ∈ E := by
  induction t with
  | finish hp =>
    refine ⟨⊥,⟨inferInstance,by simp⟩,?_⟩
    intro d
    simp [response]
  | @gate V l f g R v w c left right next old split ih =>
    obtain ⟨E,rank,he⟩ := ih
    let A := fun i => R i * (f*g)
    let F := span K (Set.range A)
    have bound : Bound (E ⊔ F) ((l+1)^2) :=
      (rank.sup (columns A)).weaken (by rw [Fintype.card_fin];nlinarith)
    refine ⟨E ⊔ F,bound,?_⟩
    intro d
    have err : ∑ i, d (c i) • (R i * (f*g)) ∈ F := by
      exact F.sum_mem fun i _ => F.smul_mem _ (subset_span (Set.mem_range_self i))
    refine Submodule.mem_sup.mpr ⟨_,he d,_,err,?_⟩
    rw [response_expand R v w c split d]
    abel

lemma actual_cut (h : P.Valid b (k+l)) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val))
    (t : Trace p (P.V k) l R v) :
    ∃ E, Cut k l r (P.charges k) (P.V k) (span K (Set.range R)) E := by
  obtain ⟨E,he,rem⟩ := t.variations
  let U := span K (Set.range R)
  have hU : Bound U (2*l+1) := (columns R).weaken (by simp)
  have hk : k ≤ k+l := by omega
  obtain ⟨finite,eq⟩ := h.total hk Route.top_finite
  rw [Route.top_rank,zero_add] at eq
  have resp (d : Diff K) (fix : d ∈ P.freeze ⊤ k) : responseMap R v d ∈ P.V k * U := by
    change ∑ i, R i * vary d (v i) ∈ P.V k * U
    apply Submodule.sum_mem
    intro i _
    exact mul_mem_mul_rev (h.preserve hk fix (t.slots i)) (subset_span (Set.mem_range_self _))
  obtain ⟨F,hF,hf⟩ := factor_response (responseMap R v) _ finite resp
  have hrest := hF.sup he
  refine ⟨F ⊔ E,history_bound (h.history hk),hU,hrest.finite,?_,?_⟩
  · unfold Route.charges
    have := hrest.le
    omega
  intro q hq
  obtain ⟨d,rfl⟩ := tangent_surjective hd hi (mem_low.mp hq)
  rw [←sup_assoc]
  exact Submodule.mem_sup.mpr ⟨_,hf d,_,rem d,by change response R v d + _ = _;abel⟩

/-- Exact slot rank and the quotient modulo the degree-r polynomial space.
The first inequality is cleared of the denominator k+2. -/
theorem input_slot_rank (h : P.Valid b (k+l)) (ha : a≤k) (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun i : Fin (r+1) => p.coeff i.val))
    (t : Trace p (P.V k) l R v) :
    (k+2)*(2*l) ≤ (k+2)*finrank K (slots R)+(totalCost (k+l)-r-P.charges a) ∧
    finrank K (highQuotient (P.V k) (slots R) r) ≤ totalCost (k+l)-r-P.charges a := by
  obtain ⟨E,cut⟩ := actual_cut h hd hi t
  have charges : P.charges a ≤ P.charges k :=
    Finset.sum_le_sum_of_subset (Finset.range_mono ha)
  have upper := projected cut (slots_le R)
  have lower := cut.reverse_size
  have one := Nat.mul_le_mul_left (k+2) (readout_one R)
  rw [Nat.mul_add,Nat.mul_one] at lower one
  omega

#print axioms trace_exists
#print axioms input_slot_rank
end
end MultiplicationBudget.SlotResponse
