module

public import MatrixCertificates.DegreeSixAlgebraic
public import MatrixCertificates.MultiplicationSparseSymbolic
import all MatrixCertificates.RationalHighObstruction
import all MatrixCertificates.MultiplicationSymbolicCharts

/-! Five gates: stopping at a degree strictly greater than 20 requires
strict growth at every gate. Count gap parameters at the first three gates
and raw normalized factor parameters at the last two. -/

public section

namespace MultiplicationBudget.FiveUpper
open Polynomial MultiplicationBudget.Normal SparseGate
open RationalChart
open Symbolic (New Out GapArgs sparseBase map_factor preserve_old subtract_old_compatible)
noncomputable section

private def cost (ds : List ℕ) (i j : ℕ) : ℕ :=
  if ds.length ≤ 4 then (gaps (changeHeight ds i j) ds).card else (i-1)+(j-1)

private def check : ℕ → List ℕ → ℕ → Bool
  | 0, ds, c => decide (20 < ds.getLast?.getD 0 → c + ds.length < ds.getLast?.getD 0 + 1)
  | n+1, ds, c =>
    (List.range ds.length).all fun i =>
    (List.range ds.length).all fun j =>
      let z := PivotCount.deg ds ⟨i,j⟩
      if ds.getLast?.getD 0 < z then check n (ds ++ [z]) (c + cost ds i j) else true

set_option maxRecDepth 250000 in
set_option maxHeartbeats 0 in
private theorem checked : check 5 [0,1] 0 = true := by decide +kernel

private def sparseGate {α : Type} (bs : Basis α) (ds : List ℕ) (i j : ℕ) :
    Basis (GapArgs α ds i j) :=
  let old := liftBasis (Sum.inl : α→GapArgs α ds i j) bs
  (sparseBase old i j +
    ∑ k : gaps (changeHeight ds i j) ds,
      (MvPolynomial.X (Sum.inr k) : Coeff (GapArgs α ds i j)) • (X : (Coeff (GapArgs α ds i j))[X])^(k:ℕ)) :: old

private theorem spec_sparseGate {α : Type} (bs : Basis α) (ds : List ℕ) (i j : ℕ)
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
private theorem sparseGate_reproduces {α : Type} (bs : Basis α) (ds : List ℕ)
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

private abbrev Identity (r : ℕ) := MvPolynomial (Fin (r+1)) ℚ
private def record (r : ℕ) (q : Identity r) (p : ℝ[X]) : Prop :=
  evaluate (fun i : Fin (r+1) => p.coeff i) q = 0

private def Covered {α : Type} (bs : Basis α) (ds : List ℕ) (n r : ℕ) : Prop :=
  ∃ q : Identity r, q ≠ 0 ∧ ∀ (u : α → ℝ) (V : Space ℝ) (p : ℝ[X]),
    Compatible (spec u bs) ds → V ≤ spanList (spec u bs) →
    Computes V n p → p.natDegree = r → record r q p

private def Branch {α : Type} (bs : Basis α) (ds : List ℕ) (n r i j : ℕ) : Prop :=
  ∃ q : Identity r, q ≠ 0 ∧ ∀ (u : α → ℝ) (xs ys : List ℝ) (V : Space ℝ) (p : ℝ[X]),
    xs.length = i-1 → ys.length = j-1 → Compatible (spec u bs) ds →
    V ≤ spanList ((Normal.factor (spec u bs) i xs * Normal.factor (spec u bs) j ys) :: spec u bs) →
    Computes V n p → p.natDegree = r → record r q p

private theorem split_all {α : Type} {bs : Basis α} {ds : List ℕ} {n r : ℕ}
    (children : ∀ i j, i ≤ bs.length → j ≤ bs.length → Branch bs ds n r i j) :
    Covered bs ds (n+1) r := by
  classical
  let Ix := Fin (bs.length+1)
  have leaf (s : Ix × Ix) : Branch bs ds n r s.1 s.2 :=
    children _ _ (Nat.le_of_lt_succ s.1.isLt) (Nat.le_of_lt_succ s.2.isLt)
  choose polys hne hvan using leaf
  refine ⟨∏ s, polys s, Finset.prod_ne_zero_iff.mpr (fun s _ => hne s), ?_⟩
  intro u V p comp inc prog degree
  cases prog with
  | @gate _ _ _ f g hf hg rest =>
    obtain ⟨i, hi, a, b, xs, hx, ef⟩ := repr_factor (inc hf)
    obtain ⟨j, hj, c, d, ys, hy, eg⟩ := repr_factor (inc hg)
    have sub := include_product hi hj a b c d xs ys ef eg
    rw [length_spec] at hi hj
    let s : Ix × Ix := (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
    have h := hvan s u xs ys _ p hx hy comp ((sup_le_sup_right inc _).trans sub) rest degree
    unfold record at h ⊢
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ s) h

private theorem certify {r : ℕ} (high : 20 < r) (n : ℕ) :
    ∀ {α : Type} [Fintype α] (bs : Basis α) (ds : List ℕ),
    2^n * ds.getLast?.getD 0 ≤ 32 →
    (∀ d ∈ ds, d ≤ 16 ∨ d = ds.getLast?.getD 0) →
    check n ds (Fintype.card α) = true → Covered bs ds n r := by
  induction n with
  | zero =>
    intro α _ bs ds _ prev hc
    by_cases yes : ∃ u, Compatible (spec u bs) ds
    · obtain ⟨u,hu⟩ := yes
      by_cases last : ds.getLast?.getD 0 = r
      · have bound := (of_decide_eq_true hc) (show 20 < ds.getLast?.getD 0 by omega)
        have len := hu.length_eq
        rw [length_spec] at len
        have small : Fintype.card (Out α bs.length) < r+1 := by simp [Out]; omega
        obtain ⟨q,hq,ev⟩ := RationalChart.rational_relation small
          (fun i => (finalPoly bs).coeff (i:ℕ))
        refine ⟨q,hq,?_⟩
        intro w V p _ inc prog _
        cases prog with
        | finish hp =>
          obtain ⟨t,ht⟩ := output_reproduces bs w p (inc hp)
          unfold record
          rw [← ht]
          simp only [Polynomial.coeff_map]
          exact ev t
      · refine ⟨1,one_ne_zero,?_⟩
        intro w V p comp inc prog ep
        cases prog with
        | finish hp =>
          rcases prev _ (comp.span_degree_mem (inc hp)) with h | h <;> omega
    · exact ⟨1,one_ne_zero,fun u _ _ c => False.elim (yes ⟨u,c⟩)⟩
  | succ n ih =>
    intro α _ bs ds cap prev hc
    by_cases yes : ∃ u, Compatible (spec u bs) ds
    case neg => exact ⟨1,one_ne_zero,fun u _ _ c => False.elim (yes ⟨u,c⟩)⟩
    obtain ⟨u,hu⟩ := yes
    have len := hu.length_eq
    rw [length_spec] at len
    have half : 2^n * ds.getLast?.getD 0 ≤ 16 := by
      rw [pow_succ', Nat.mul_assoc] at cap
      omega
    have limit : ds.getLast?.getD 0 ≤ 16 := by
      have one : 1 ≤ 2^n := Nat.one_le_pow _ _ (by decide)
      have t := Nat.mul_le_mul_right (ds.getLast?.getD 0) one
      omega
    apply split_all
    intro i j hi hj
    let z := PivotCount.deg ds ⟨i,j⟩
    by_cases grow : ds.getLast?.getD 0 < z
    case neg =>
      refine ⟨1, one_ne_zero, ?_⟩
      intro w xs ys V p _ _ comp inc prog ep
      have low := remaining_bound prog (ds.getLast?.getD 0) (fun _ hv =>
        comp.product_span_bound (by simpa only [length_spec] using hi)
          (by simpa only [length_spec] using hj) xs ys (le_of_not_gt grow) (inc hv))
      omega
    have nextCheck : check n (ds ++ [z]) (Fintype.card α + cost ds i j) = true := by
      rw [check, List.all_eq_true] at hc
      have h := hc i (List.mem_range.mpr (by omega))
      rw [List.all_eq_true] at h
      have t := h j (List.mem_range.mpr (by omega))
      change (if ds.getLast?.getD 0 < z then check n (ds ++ [z]) (Fintype.card α + cost ds i j) else true) = true at t
      rwa [ite_eq_left grow] at t
    have nextCap : 2^n * (ds ++ [z]).getLast?.getD 0 ≤ 32 := by
      simp only [List.getLast?_append, List.getLast?_singleton]
      have di := hu.lookup_le (by simpa only [length_spec] using hi)
      have dj := hu.lookup_le (by simpa only [length_spec] using hj)
      have hz : z ≤ 2 * ds.getLast?.getD 0 := by change ds[i]?.getD 0 + ds[j]?.getD 0 ≤ _; omega
      exact (Nat.mul_le_mul_left _ hz).trans (by rwa [← Nat.mul_assoc, ← pow_succ])
    have nextPrev : ∀ d ∈ ds ++ [z], d ≤ 16 ∨ d = (ds ++ [z]).getLast?.getD 0 := by
      intro d hd
      rcases List.mem_append.mp hd with h | h
      · exact Or.inl ((hu.mem_le_last h).trans limit)
      · exact Or.inr (by simp [List.mem_singleton.mp h])
    by_cases early : ds.length ≤ 4
    · have sz : Fintype.card (GapArgs α ds i j) = Fintype.card α + cost ds i j := by
        simp [GapArgs, cost, early]
      obtain ⟨q,hq,hv⟩ := ih (sparseGate bs ds i j) _ nextCap nextPrev (sz.symm ▸ nextCheck)
      refine ⟨q,hq,?_⟩
      intro w xs ys V p _ _ comp inc prog deg
      have hi' : i ≤ (spec w bs).length := by simpa only [length_spec] using hi
      have hj' : j ≤ (spec w bs).length := by simpa only [length_spec] using hj
      obtain ⟨t,a,ha,he⟩ := sparseGate_reproduces bs ds w comp hi hj xs ys
      have dp := comp.product_degree hi' hj' xs ys
      apply hv t V p _ _ prog deg
      · change Compatible _ (ds ++ [PivotCount.deg ds ⟨i,j⟩])
        rw [he, ← dp]
        exact subtract_old_compatible comp
          ((comp.factor_spec hi' xs).1.mul (comp.factor_spec hj' ys).1) ha (dp ▸ grow)
      · rw [he]
        exact inc.trans (preserve_old ha)
    · have sz : Fintype.card (New α i j) = Fintype.card α + cost ds i j := by
        simp [New, cost, early]
      obtain ⟨q,hq,hv⟩ := ih (addGate bs i j) _ nextCap nextPrev (sz.symm ▸ nextCheck)
      refine ⟨q,hq,?_⟩
      intro w xs ys V p hx hy comp inc prog deg
      obtain ⟨t,he⟩ := gate_reproduces bs i j w xs ys hx hy
      apply hv t V p _ _ prog deg
      · rw [he]
        exact comp.product_compat (by simpa only [length_spec] using hi)
          (by simpa only [length_spec] using hj) xs ys grow
      · rwa [he]

theorem rational_obstruction {r : ℕ} (hr : 20 < r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ RationalChart.outputs 5 r, MvPolynomial.aeval v q = 0 := by
  let bs : Basis Empty := [Polynomial.X]
  have init (u : Empty → ℝ) : spec u bs = [Polynomial.X] := by simp [spec,bs]
  obtain ⟨q,hq,hv⟩ := certify hr 5 bs [0,1] (by decide)
    (by intro d hd; simp at hd; left; omega) (by simpa using checked)
  refine ⟨q, hq, ?_⟩
  rintro v ⟨p, n, hn, prog, ep, eqv⟩
  rw [show v = fun i : Fin (r+1) => p.coeff i from funext eqv]
  by_cases eq : n = 5
  · subst n
    exact hv (fun _ => 0) _ _ (by rw [init]; exact compatible_start)
      (by rw [init]; exact inputs_le) prog ep
  · have dif := remaining_bound prog 1 inputs_degree_le_one
    have hp : 2^n ≤ (2:ℕ)^4 := Nat.pow_le_pow_right (by decide) (by omega)
    omega

open AlgebraicBoundary

theorem algebraic_le_twenty : D 5 ≤ 20 := by
  by_contra! h
  obtain ⟨q,hq,hv⟩ := rational_obstruction h
  exact hq ((D_greatest 5).1 q fun v hp => hv v hp.2)

theorem real_le_twenty : d 5 ≤ 20 := (d_le_D 5).trans algebraic_le_twenty

end
end MultiplicationBudget.FiveUpper
