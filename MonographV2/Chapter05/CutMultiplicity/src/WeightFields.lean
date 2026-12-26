import ObservedRank

/-! Raw coefficients in the basis of the actual program. The last
coordinate at each stage multiplies the immediately preceding product. -/
open Polynomial Module Submodule
open MultiplicationBudget.ReverseBounds MultiplicationBudget.CutRanks
open MultiplicationBudget.Variations MultiplicationBudget.BudgetAsymptotics.Circuit

namespace MultiplicationBudget.SlotResponse
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {P : Route K} {n b i k l a r : ℕ}
  {p : K[X]} {t : Finset K}

inductive Coordinates (P : Route K) : ℕ → K[X] → Finset K → Prop where
  | start (u v : K) : Coordinates P 0 (u • (1:K[X]) + v • X) {u,v}
  | append {i : ℕ} {q : K[X]} {s : Finset K} (c : K) (old : Coordinates P i q s) :
      Coordinates P (i+1) (q+c • P.product i) (insert c s)

inductive WeightList (P : Route K) : ℕ → Finset K → Prop where
  | start : WeightList P 0 ∅
  | step {i : ℕ} {s t u : Finset K} (old : WeightList P i s)
      (left : Coordinates P i (P.f i) t) (right : Coordinates P i (P.g i) u) :
      WeightList P (i+1) (s∪t∪u)

lemma get_coordinates (h : P.Valid b n) (hi : i ≤ n) (hp : p∈P.V i) :
    ∃ t, Coordinates P i p t := by
  induction i generalizing p with
  | zero =>
    rw [h.init] at hp
    obtain ⟨a,c,rfl⟩ := Submodule.mem_span_pair.mp hp
    exact ⟨_,.start a c⟩
  | succ i ih =>
    rw [(h.gate i hi).next] at hp
    obtain ⟨q,hq,c,rfl⟩ := split_mem hp
    obtain ⟨t,old⟩ := ih (by omega) hq
    exact ⟨_,.append c old⟩

lemma get_weights (h : P.Valid b n) (hi : i ≤ n) : ∃ t, WeightList P i t := by
  induction i with
  | zero => exact ⟨_,.start⟩
  | succ i ih =>
    obtain ⟨t,old⟩ := ih (by omega)
    obtain ⟨l,left⟩ := get_coordinates h (by omega : i≤n) (h.gate i hi).left
    obtain ⟨r,right⟩ := get_coordinates h (by omega : i≤n) (h.gate i hi).right
    exact ⟨_,.step old left right⟩

variable [CharZero K] {d : Diff K}

private lemma coordinates_freeze (h : P.Valid b n) (hi : i ≤ n)
    (hd : d ∈ P.freeze ⊤ i) (coords : Coordinates P i p t) :
    p ∈ P.V i ∧ (vary d p=0 ↔ ∀ y ∈ t, d y=0) := by
  induction coords with
  | start u v =>
    constructor
    · rw [h.init]
      exact Submodule.mem_span_pair.mpr ⟨u,v,rfl⟩
    rw [vary_add,vary_smul,vary_smul,vary_unit,vary_X,smul_zero,smul_zero,zero_add,zero_add]
    constructor
    · intro eq
      have a := congrArg (fun q : K[X] => q.coeff 0) eq
      have b := congrArg (fun q : K[X] => q.coeff 1) eq
      simp [smul_eq_C_mul] at a b
      simp [a,b]
    intro hh
    rw [hh u (by simp),hh v (by simp),zero_smul,zero_smul,zero_add]
  | @append i q s c old ih =>
    have prev := P.freeze_le ⊤ (Nat.le_succ i) hd
    obtain ⟨mem,iff⟩ := ih (by omega) prev
    have gate := h.gate i hi
    constructor
    · rw [gate.next]
      exact (adjoin (P.V i) (P.product i)).add_mem (old_mem mem)
        ((adjoin (P.V i) (P.product i)).smul_mem c (new_mem _ _))
    rw [vary_add,vary_smul,P.product_fixed hd (Nat.lt_succ_self i),smul_zero,zero_add]
    constructor
    · intro he
      have hz : d c=0 := by
        by_contra ne
        have eg := eq_neg_of_add_eq_zero_left he
        exact gate.fresh (((P.V i).smul_mem_iff ne).mp (by
          rw [show d c • P.product i = -vary d q by rw [eg,neg_neg]]
          exact (P.V i).neg_mem (h.preserve (by omega : i≤n) prev mem)))
      rw [hz,zero_smul,add_zero] at he
      simpa only [Finset.forall_mem_insert] using And.intro hz (iff.mp he)
    intro hh
    rw [Finset.forall_mem_insert] at hh
    rw [hh.1,zero_smul,add_zero,iff.mpr hh.2]

theorem freeze_weight_kernel (h : P.Valid b n) (hi : i ≤ n) (data : WeightList P i t) :
    P.freeze ⊤ i = (observe t).ker := by
  induction data with
  | start =>
    ext d
    rw [observe_kernel,Route.freeze]
    simp
  | @step i s t u old left right ih =>
    ext d
    rw [P.freezes,observe_kernel,Finset.forall_mem_union,Finset.forall_mem_union]
    have prev : d ∈ P.freeze ⊤ i ↔ ∀ x ∈ s, d x = 0 := by
      rw [ih (by omega),observe_kernel]
    constructor
    · rintro ⟨⟨fix,f⟩,g⟩
      exact ⟨⟨prev.mp fix,(coordinates_freeze h (by omega) fix left).2.mp f⟩,
        (coordinates_freeze h (by omega) fix right).2.mp g⟩
    rintro ⟨⟨hs,ht⟩,hu⟩
    have fix := prev.mpr hs
    exact ⟨⟨fix,(coordinates_freeze h (by omega) fix left).2.mpr ht⟩,
      (coordinates_freeze h (by omega) fix right).2.mpr hu⟩

/-- Total raw parameters in the factors before the cut, minus the
transcendence rank of their field of definition. -/
def rawLoss (i : ℕ) (t : Finset K) := i^2+3*i-transcendenceRank t

theorem charges_eq_raw (h : P.Valid b n) (hi : i ≤ n) (data : WeightList P i t) :
    P.charges i = rawLoss i t := by
  have eq := (h.total hi Route.top_finite).2
  rw [Route.top_rank,zero_add,freeze_weight_kernel h hi data,observed_rank] at eq
  unfold rawLoss Route.charges
  omega

/-- One gate adds its two lists of coefficients to the earlier field.
Subtracting consecutive transcendence ranks gives the new freedom. -/
theorem raw_increment {u : Finset K} (h : P.Valid b n) (hi : i < n)
    (before : WeightList P i t) (after : WeightList P (i+1) u) :
    transcendenceRank u + P.loss ⊤ i = transcendenceRank t + 2*(i+2) := by
  have eq := (h.step hi (h.total hi.le Route.top_finite).1).2
  rwa [freeze_weight_kernel h hi.le before,freeze_weight_kernel h hi after,observed_rank,observed_rank] at eq

theorem raw_cut_of_trace (h : P.Valid b (k+l)) (ha : a ≤ k)
    (wt : WeightList P a t) (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    {R v : Fin (2*l+1) → K[X]} (tr : Trace p (P.V k) l R v) :
    (k+2)*(2*l) ≤ (k+2)*finrank K (slots R)+(totalCost (k+l)-r-rawLoss a t) ∧
    finrank K (highQuotient (P.V k) (slots R) r) ≤ totalCost (k+l)-r-rawLoss a t := by
  rw [←charges_eq_raw h (by omega) wt]
  exact input_slot_rank h ha hd hi tr

/-- Section 5.4, with the original raw coefficient count, excluding the
final readout. Both the trace and the weights are produced by the route. -/
theorem raw_cut_rank (h : P.Valid b (k+l)) (ha : a ≤ k)
    (hit : p∈P.V (k+l)) (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val)) :
    ∃ t R v, WeightList P a t ∧ Trace p (P.V k) l R v ∧
      (k+2)*(2*l) ≤ (k+2)*finrank K (slots R)+(totalCost (k+l)-r-rawLoss a t) ∧
      finrank K (highQuotient (P.V k) (slots R) r) ≤ totalCost (k+l)-r-rawLoss a t := by
  obtain ⟨t,wt⟩ := get_weights h (by omega : a ≤ k+l)
  obtain ⟨R,v,tr,rank⟩ := slot_rank_of_route h ha hit hd hi
  rw [charges_eq_raw h (by omega) wt] at rank
  exact ⟨t,R,v,wt,tr,rank⟩

#print axioms freeze_weight_kernel
#print axioms charges_eq_raw
#print axioms raw_increment
#print axioms raw_cut_of_trace
#print axioms raw_cut_rank
end
end MultiplicationBudget.SlotResponse
