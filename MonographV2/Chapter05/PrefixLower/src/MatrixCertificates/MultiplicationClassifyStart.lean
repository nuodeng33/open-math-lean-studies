module

public import MatrixCertificates.MultiplicationOcticBasis
public import MatrixCertificates.MultiplicationSmallTrees

@[expose] public section

/-! The first three gates, including low degree and redundant products.
Only the strictly doubling branch reaches the common normalized octic prefix. -/
namespace MultiplicationBudget.Classify32
open Polynomial Symbolic SparseGate MultiplicationBudget.Normal HighStrip
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

private def powers (A : Type*) [CommRing A] : ℕ → List A[X]
  | 0 => []
  | d+1 => X^(d+1) :: powers A d
private def pdegs : ℕ → List ℕ
  | 0 => [0]
  | d+1 => pdegs d ++ [d+1]

private theorem last_power (d : ℕ) : (pdegs d).getLast?.getD 0 = d := by
  cases d <;> simp [pdegs]
private theorem plen (A : Type*) [CommRing A] (d : ℕ) : (powers A d).length=d := by
  induction d <;> simp [powers, *]
private theorem powers_comp (d : ℕ) : Compatible (powers ℝ d) (pdegs d) := by
  induction d with
  | zero => exact .nil
  | succ d ih =>
    have c:=Compatible.cons ih (X^(d+1)) (monic_X_pow _) (by simp [last_power])
    simpa [powers,pdegs] using c
private def powerBasis (d : ℕ) : Basis Empty := powers (Coeff Empty) d
private theorem spec_powers (d : ℕ) (v : Empty → ℝ) :
    spec v (powerBasis d) = powers ℝ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (X^(d+1) : (Coeff Empty)[X]).map (MvPolynomial.eval v) ::
      spec v (powerBasis d) = X^(d+1) :: powers ℝ d
    simp [ih]
private theorem included (d k : ℕ) (hk : k≤d) : (X^k : ℝ[X]) ∈ spanList (powers ℝ d) := by
  induction d with
  | zero =>
    obtain rfl : k=0 := by omega
    simpa using one_mem (powers ℝ 0)
  | succ d ih =>
    by_cases h : k≤d
    · exact tail_le _ _ (ih h)
    · obtain rfl : k=d+1 := by omega
      exact head_mem _ _
private theorem all_low {d : ℕ} {p : ℝ[X]} (h : p.natDegree ≤ d) :
    p∈spanList (powers ℝ d) := by
  rw [p.as_sum_range_C_mul_X_pow' (n:=d+1) (by omega)]
  apply Submodule.sum_mem
  intro i hi
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (included d i (by have := Finset.mem_range.mp hi; omega))

private theorem powers_small (d n : ℕ) (size : genericCost n d < 33) :
    Accounts (powerBasis d) (pdegs d) n := by
  obtain ⟨q,hq,h⟩ := generic_budget n (powerBasis d)
    (by simpa [powerBasis,plen] using size)
  exact ⟨q,hq,fun v V p _ inc pr _ => Or.inr (h v V p inc pr)⟩

private theorem to_powers {α : Type} {bs : Basis α} {ds : List ℕ} {n d i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (ho : ds.getLast?.getD 0 ≤ d)
    (hn : PivotCount.deg ds ⟨i,j⟩ ≤ d) (next : Accounts (powerBasis d) (pdegs d) n) :
    Branch bs ds n i j := by
  obtain ⟨q,hq,h⟩ := next
  refine ⟨q,hq,?_⟩
  intro u xs ys V p _ _ comp inc prog degree
  let empty : Empty → ℝ := Empty.elim
  apply h empty V p (spec_powers d empty ▸ powers_comp d) _ prog degree
  rw [spec_powers]
  apply inc.trans
  apply sup_le
  · intro f hf
    exact all_low ((comp.span_degree_le hf).trans ho)
  · apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact all_low ((comp.product_degree (by simpa only [length_spec] using hi)
      (by simpa only [length_spec] using hj) xs ys).le.trans hn)

private theorem transfer {α β : Type} {b : Basis α} {c : Basis β} {ds : List ℕ} {n : ℕ}
    (next : Accounts c ds n) (change : ∀ u, ∃ v, spec u b = spec v c) :
    Accounts b ds n := by
  obtain ⟨q,hq,h⟩ := next
  refine ⟨q,hq,?_⟩
  intro u V p comp inc prog degree
  obtain ⟨v,e⟩ := change u
  exact h v V p (e ▸ comp) (e ▸ inc) prog degree

private def quarticBasis : Basis (Fin 1) := [G (MvPolynomial.X 0),X^2,X]
private theorem spec_quartic (u : Fin 1 → ℝ) :
    spec u quarticBasis=[G (u 0),X^2,X] := by simp [spec,quarticBasis,G]

private abbrev Gap4 := gaps (changeHeight [0,1,2] 2 2) [0,1,2]
private abbrev Gap8 := gaps (changeHeight [0,1,2,4] 3 3) [0,1,2,4]
private def k3 : Gap4 := ⟨3,by decide⟩
private def a3 : Gap8 := ⟨3,by decide⟩
private def a5 : Gap8 := ⟨5,by decide⟩
private def a6 : Gap8 := ⟨6,by decide⟩

private theorem transfer_quartic (v : GapArgs Empty [0,1,2] 2 2 → ℝ) :
    ∃ u, spec v (sparseGate (powerBasis 2) [0,1,2] 2 2)=spec u quarticBasis := by
  refine ⟨![v (Sum.inr k3)],?_⟩
  rw [spec_sparseGate,spec_powers,spec_quartic]
  have un : (Finset.univ : Finset Gap4) = {k3} := by decide
  rw [un,Finset.sum_singleton]
  norm_num [sparseBase,Normal.factor,linearPart,powers,G,k3,smul_eq_C_mul]; ring

private theorem transfer_octic (v : GapArgs (Fin 1) [0,1,2,4] 3 3 → ℝ) :
    ∃ u, spec v (sparseGate quarticBasis [0,1,2,4] 3 3)=spec u octicBasis := by
  let c := v (Sum.inl 0)
  refine ⟨![c,v (Sum.inr a6),v (Sum.inr a5),v (Sum.inr a3)],?_⟩
  rw [spec_sparseGate,spec_quartic,spec_octic]
  have t2 : (![c,v (Sum.inr a6),v (Sum.inr a5),v (Sum.inr a3)] : Fin 4 → ℝ) 2 =
      v (Sum.inr a5) := rfl
  have t3 : (![c,v (Sum.inr a6),v (Sum.inr a5),v (Sum.inr a3)] : Fin 4 → ℝ) 3 =
      v (Sum.inr a3) := rfl
  rw [t2,t3]
  have un : (Finset.univ : Finset Gap8) = {a3,a5,a6} := by decide
  have ne35 : a3 ≠ a5 := by decide
  have ne36 : a3 ≠ a6 := by decide
  have ne56 : a5 ≠ a6 := by decide
  rw [un]
  simp only [Finset.sum_insert (by simp [ne35,ne36] : a3 ∉ ({a5,a6} : Finset Gap8)),
    Finset.sum_insert (by simp [ne56] : a5 ∉ ({a6} : Finset Gap8)),Finset.sum_singleton]
  norm_num [sparseBase,Normal.factor,linearPart,H,a3,a5,a6,c,smul_eq_C_mul]; ring

private theorem from_cubic : Accounts (powerBasis 3) [0,1,2,3] 4 := by
  apply gate_split
  intro i j hij hj
  change j≤3 at hj
  have hi := hij.trans hj
  by_cases cutoff : PivotCount.deg [0,1,2,3] ⟨i,j⟩ ≤ 4
  · exact to_powers hi hj (by decide) cutoff (powers_small 4 3 (by decide))
  interval_cases i <;> interval_cases j <;> first
    | omega
    | exact False.elim (cutoff (by decide))
    | apply sparse_step (by decide) (by decide) (by decide);
      apply small_2_3_5_1 _ rfl; decide
    | apply sparse_step (by decide) (by decide) (by decide);
      apply small_2_3_6_2 _ rfl; decide

private theorem from_quartic (oct : Accounts octicBasis [0,1,2,4,8] 3) :
    Accounts quarticBasis [0,1,2,4] 4 := by
  apply gate_split
  intro i j hij hj
  change j≤3 at hj
  have hi := hij.trans hj
  by_cases cutoff : PivotCount.deg [0,1,2,4] ⟨i,j⟩ ≤ 4
  · exact to_powers hi hj (by decide) cutoff (powers_small 4 3 (by decide))
  interval_cases i <;> interval_cases j <;> first
    | omega
    | exact False.elim (cutoff (by decide))
    | apply sparse_step (by decide) (by decide) (by decide);
      apply small_2_4_5_2 _ rfl; decide
    | apply sparse_step (by decide) (by decide) (by decide);
      apply small_2_4_6_3 _ rfl; decide
    | apply sparse_step (by decide) (by decide) (by decide); exact transfer oct transfer_octic

private theorem from_quadratic (oct : Accounts octicBasis [0,1,2,4,8] 3) :
    Accounts (powerBasis 2) [0,1,2] 5 := by
  apply gate_split
  intro i j hij hj
  change j≤2 at hj
  have hi:=hij.trans hj
  by_cases cutoff : PivotCount.deg [0,1,2] ⟨i,j⟩ ≤ 3
  · exact to_powers hi hj (by decide) cutoff from_cubic
  interval_cases i <;> interval_cases j <;> first
    | exact False.elim (cutoff (by decide))
    | apply sparse_step (by decide) (by decide) (by decide); exact transfer (from_quartic oct) transfer_quartic

theorem of_octic (oct : Accounts octicBasis [0,1,2,4,8] 3) :
    Accounts ([Polynomial.X] : Basis Empty) [0,1] 6 := by
  apply gate_split
  intro i j hij hj
  have hi:=hij.trans hj
  apply to_powers hi hj (d:=2) (by decide) _ (from_quadratic oct)
  change j ≤ 1 at hj
  have hi' : i ≤ 1 := hi
  interval_cases i <;> interval_cases j <;> decide

end
end MultiplicationBudget.Classify32
