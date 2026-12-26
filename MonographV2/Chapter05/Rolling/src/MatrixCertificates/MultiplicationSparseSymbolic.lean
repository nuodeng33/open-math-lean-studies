module

public import MatrixCertificates.MultiplicationSparseGate
public import MatrixCertificates.MultiplicationSymbolicCharts

@[expose] public section

namespace MultiplicationBudget.Symbolic
open Polynomial MultiplicationBudget.Normal SparseGate
noncomputable section

abbrev GapArgs (α : Type) (ds : List ℕ) (i j : ℕ) :=
  α ⊕ gaps (changeHeight ds i j) ds

def sparseBase {K : Type} [CommRing K] (bs : List K[X]) (i j : ℕ) :=
  Normal.factor bs i [] * Normal.factor bs j []

def sparseGate {α : Type} (bs : Basis α) (ds : List ℕ) (i j : ℕ) :
    Basis (GapArgs α ds i j) :=
  let old := liftBasis (Sum.inl : α→GapArgs α ds i j) bs
  (sparseBase old i j +
    ∑ k : gaps (changeHeight ds i j) ds,
      (MvPolynomial.X (Sum.inr k) : Coeff (GapArgs α ds i j)) • (X : (Coeff (GapArgs α ds i j))[X])^(k:ℕ)) :: old

theorem spec_sparseGate {α : Type} (bs : Basis α) (ds : List ℕ) (i j : ℕ)
    (w : GapArgs α ds i j→ℝ) :
    spec w (sparseGate bs ds i j) =
      (sparseBase (spec (w ∘ Sum.inl) bs) i j +
        ∑ k : gaps (changeHeight ds i j) ds, w (Sum.inr k) • (X : ℝ[X])^(k:ℕ)) ::
      spec (w ∘ Sum.inl) bs := by
  unfold sparseGate
  change _ :: spec w (liftBasis _ _) = _
  rw [spec_lift]
  congr 1
  change Polynomial.map _ (_+_) = _
  simp only [sparseBase,Polynomial.map_add,Polynomial.map_mul,map_factor,List.map_nil]
  change Normal.factor (spec w (liftBasis _ bs)) i [] * Normal.factor (spec w (liftBasis _ bs)) j [] +
    Polynomial.map _ _ = _
  rw [spec_lift]
  congr 1
  simp [smul_eq_C_mul,Polynomial.map_sum]

/-- The added generator differs from the actual product by an already
available vector. This is the required specialization statement for an
overapproximating gate with parameters only at missing powers. -/
theorem sparseGate_reproduces {α : Type} (bs : Basis α) (ds : List ℕ)
    (u : α→ℝ) (h : Compatible (spec u bs) ds) {i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (xs ys : List ℝ) :
    ∃ w : GapArgs α ds i j→ℝ, ∃ a ∈ spanList (spec u bs),
      spec w (sparseGate bs ds i j) =
        (Normal.factor (spec u bs) i xs * Normal.factor (spec u bs) j ys - a) :: spec u bs := by
  obtain ⟨a,ha,weights,eq⟩ := product_gap_parameters h
    (by simpa only [length_spec] using hi) (by simpa only [length_spec] using hj) xs ys
  let w : GapArgs α ds i j→ℝ := Sum.elim u weights
  refine ⟨w,a,ha,?_⟩
  rw [spec_sparseGate]
  change (sparseBase (spec u bs) i j + ∑ k, weights k • (X : ℝ[X])^(k:ℕ)) :: spec u bs = _
  rw [eq]
  congr 1
  unfold sparseBase
  abel

theorem preserve_old {K : Type} [Field K] {bs : List K[X]} {p a : K[X]}
    (h : a ∈ spanList bs) : spanList (p::bs) ≤ spanList ((p-a)::bs) := by
  refine sup_le (tail_le ..) (Submodule.span_le.mpr ?_)
  intro y hy
  have eq : y=p := Set.mem_singleton_iff.mp hy
  rw [eq]
  simpa using (spanList ((p-a)::bs)).add_mem (head_mem (p-a) bs) (tail_le (p-a) bs h)

theorem subtract_old_compatible {K : Type} [Field K] {bs : List K[X]} {ds : List ℕ}
    (c : Compatible bs ds) {p a : K[X]} (hm : p.Monic) (ha : a ∈ spanList bs)
    (hd : ds.getLast?.getD 0 < p.natDegree) :
    Compatible ((p-a)::bs) (ds++[p.natDegree]) := by
  have small : a.natDegree<p.natDegree := (c.span_degree_le ha).trans_lt hd
  have eq : (p-a).natDegree=p.natDegree := by
    rw [sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt (by simpa using small)]
  rw [←eq]
  apply Compatible.cons c
  · rw [sub_eq_add_neg]
    apply hm.add_of_left
    apply degree_lt_degree
    simpa using small
  · rwa [eq]

end
end MultiplicationBudget.Symbolic
