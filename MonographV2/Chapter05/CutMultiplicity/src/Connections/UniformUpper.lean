module

public import Connections.FiveUpper
public import Connections.SecondTerm
import all Connections.FiveUpper
import all MatrixCertificates.RationalHighObstruction
import all MatrixCertificates.MultiplicationClassifyResult
import all MatrixCertificates.MultiplicationClassifyStart

/-! A rational obstruction uniform in the budget. Compress just the first
three products, then use arbitrary normalized raw factors. This proves
the first parameter bound in KHAN-SIEVE.md §1. -/

public section

namespace MultiplicationBudget.FiveUpper
open Polynomial MultiplicationBudget.Normal SparseGate RationalChart AlgebraicBoundary
open Symbolic (New Out GapArgs preserve_old subtract_old_compatible)
open Classify32 (all_low powers_comp last_power plen genericCost)
noncomputable section

private theorem cost_formula (n k : ℕ) :
    genericCost n (k+1) = 2*n*k + n^2 + k + 2 := by
  induction n generalizing k with
  | zero => simp [genericCost]; omega
  | succ n ih =>
    rw [genericCost, ih]
    simp only [Nat.add_sub_cancel]
    ring

private theorem terminal_relation (r : ℕ) {α : Type} [Fintype α] (bs : Basis α)
    (size : Fintype.card α + (1+bs.length) < r+1) :
    ∃ q : Identity r, q ≠ 0 ∧ ∀ u : α → ℝ, ∀ p ∈ spanList (spec u bs), record r q p := by
  have sz : Fintype.card (Out α bs.length) < r+1 := by simpa [Out] using size
  obtain ⟨q,hq,van⟩ := RationalChart.rational_relation sz (fun i => (finalPoly bs).coeff (i:ℕ))
  refine ⟨q,hq,?_⟩
  intro u p hp
  obtain ⟨w,hw⟩ := output_reproduces bs u p hp
  unfold record
  rw [← hw]
  simp only [Polynomial.coeff_map]
  exact van w

private theorem generic_budget (r n : ℕ) : ∀ {α : Type} [Fintype α] (bs : Basis α),
    Fintype.card α + genericCost n bs.length < r+1 →
    ∃ q : Identity r, q≠0 ∧ ∀ (u : α→ℝ) (V : Space ℝ) (p : ℝ[X]),
      V ≤ spanList (spec u bs) → Computes V n p → record r q p := by
  classical
  induction n with
  | zero =>
    intro α _ bs size
    obtain ⟨q,hq,van⟩ := terminal_relation r bs size
    refine ⟨q,hq,?_⟩
    intro u V p inc prog
    cases prog with | finish hp => exact van _ _ (inc hp)
  | succ n ih =>
    intro α _ bs size
    let Ix := Fin (bs.length+1)
    have children (s : Ix×Ix) :
        ∃ q : Identity r, q≠0 ∧ ∀ (w : New α s.1 s.2→ℝ) (V : Space ℝ) (p : ℝ[X]),
        V ≤ spanList (spec w (addGate bs s.1 s.2)) → Computes V n p → record r q p := by
      apply ih
      have lhs : (addGate bs s.1 s.2).length=bs.length+1 := by simp [addGate,liftBasis]
      rw [lhs]
      have hi := s.1.isLt
      have hj := s.2.isLt
      change s.1.val < bs.length+1 at hi
      change s.2.val < bs.length+1 at hj
      simp only [New,Fintype.card_sum,Fintype.card_fin]
      rw [genericCost] at size
      omega
    choose qs hn vals using children
    refine ⟨∏s,qs s,Finset.prod_ne_zero_iff.mpr fun i _=>hn i,?_⟩
    intro u V p inc prog
    cases prog with
    | @gate _ _ _ f g hf hg rest =>
      obtain ⟨i,hi,a,b,xs,hx,ef⟩ := repr_factor (inc hf)
      obtain ⟨j,hj,c,d,ys,hy,eg⟩ := repr_factor (inc hg)
      have sub := include_product hi hj a b c d xs ys ef eg
      rw [length_spec] at hi hj
      obtain ⟨w,ew⟩ := gate_reproduces bs i j u xs ys hx hy
      let s : Ix×Ix := (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
      have hv := vals s w _ p (by
        change _ ≤ spanList (spec w (addGate bs i j))
        rw [ew]
        exact (sup_le_sup_right inc _).trans sub) rest
      unfold record at hv ⊢
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ s) hv


private theorem terminal {r n : ℕ} {α : Type} [Fintype α] (bs : Basis α) (ds : List ℕ)
    (len : bs.length = 4) (small : Fintype.card α ≤ 4) (high : (n+3)^2 ≤ r) :
    Covered bs ds n r := by
  have sz : Fintype.card α + genericCost n bs.length < r+1 := by
    rw [len, cost_formula n 3]
    nlinarith
  obtain ⟨q,hq,ok⟩ := generic_budget r n bs sz
  exact ⟨q,hq,fun u V p _ inc prog _ => ok u V p inc prog⟩

private def std (d : ℕ) : Basis Empty := Classify32.powers (Coeff Empty) d

private theorem spec_std (d : ℕ) (v : Empty → ℝ) :
    spec v (std d) = Classify32.powers ℝ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (X^(d+1) : (Coeff Empty)[X]).map (evaluate v) ::
      spec v (std d) = X^(d+1) :: Classify32.powers ℝ d
    simp [ih]

private theorem to_std {α : Type} {bs : Basis α} {ds : List ℕ} {n r d i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (ho : ds.getLast?.getD 0 ≤ d)
    (hn : PivotCount.deg ds ⟨i,j⟩ ≤ d) (next : Covered (std d) (Classify32.pdegs d) n r) :
    Branch bs ds n r i j := by
  obtain ⟨q,hq,h⟩ := next
  refine ⟨q,hq,?_⟩
  intro u xs ys V p _ _ comp inc pr degree
  let empty : Empty → ℝ := Empty.elim
  apply h empty V p (spec_std d empty ▸ powers_comp d) _ pr degree
  rw [spec_std]
  apply inc.trans
  apply sup_le
  · intro f hf
    exact all_low ((comp.span_degree_le hf).trans ho)
  · apply Submodule.span_le.mpr
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact all_low ((comp.product_degree (by simpa only [length_spec] using hi)
      (by simpa only [length_spec] using hj) xs ys).le.trans hn)

private theorem sparse_step {α : Type} {bs : Basis α} {ds : List ℕ} {n r i j : ℕ}
    (hi : i ≤ bs.length) (hj : j ≤ bs.length)
    (grow : ds.getLast?.getD 0 < PivotCount.deg ds ⟨i,j⟩)
    (next : Covered (sparseGate bs ds i j) (ds++[PivotCount.deg ds ⟨i,j⟩]) n r) :
    Branch bs ds n r i j := by
  obtain ⟨q,hq,hv⟩ := next
  refine ⟨q,hq,?_⟩
  intro w xs ys V p _ _ comp inc prog deg
  have hi' : i ≤ (spec w bs).length := by simpa only [length_spec] using hi
  have hj' : j ≤ (spec w bs).length := by simpa only [length_spec] using hj
  obtain ⟨t,a,ha,he⟩ := sparseGate_reproduces bs ds w comp hi hj xs ys
  have dp := comp.product_degree hi' hj' xs ys
  apply hv t V p _ _ prog deg
  · rw [he, ← dp]
    exact subtract_old_compatible comp
      ((comp.factor_spec hi' xs).1.mul (comp.factor_spec hj' ys).1) ha (dp ▸ grow)
  · rw [he]
    exact inc.trans (preserve_old ha)

private theorem third {α : Type} [Fintype α] {bs : Basis α} {ds : List ℕ} {n r : ℕ}
    (len : bs.length = 3) (bound : ds.getLast?.getD 0 ≤ 4) (high : (n+3)^2 ≤ r)
    (cost : ∀ i j : Fin 4, 4 < PivotCount.deg ds ⟨i,j⟩ →
        Fintype.card (GapArgs α ds i j) ≤ 4) :
    Covered bs ds (n+1) r := by
  apply split_all
  intro i j hi hj
  by_cases low : PivotCount.deg ds ⟨i,j⟩ ≤ 4
  · exact to_std hi hj bound low (terminal _ _ rfl (by decide) high)
  apply sparse_step hi hj (bound.trans_lt (lt_of_not_ge low))
  apply terminal _ _ _ _ high
  · simp [sparseGate,liftBasis,len]
  · exact cost ⟨i,by omega⟩ ⟨j,by omega⟩ (lt_of_not_ge low)

private theorem initial {n r : ℕ} (high : (n+3)^2 ≤ r) :
    Covered ([Polynomial.X] : Basis Empty) [0,1] (n+3) r := by
  apply split_all
  intro i j hi hj
  change i ≤ 1 at hi
  change j ≤ 1 at hj
  apply to_std (d := 2) hi hj (by decide) (by interval_cases i <;> interval_cases j <;> decide)
  apply split_all
  intro i j hi hj
  change i ≤ 2 at hi
  change j ≤ 2 at hj
  by_cases low : PivotCount.deg (Classify32.pdegs 2) ⟨i,j⟩ ≤ 3
  · apply to_std hi hj (by decide) low
    exact third rfl (by decide) high (by decide +kernel)
  have ij : i = 2 ∧ j = 2 := by
    interval_cases i <;> interval_cases j <;> first | decide | exact False.elim (low (by decide))
  obtain ⟨rfl,rfl⟩ := ij
  apply sparse_step hi hj (by decide)
  exact third rfl (by decide) high (by decide +kernel)

/-- A single rational relation obstructs all real outputs of degree r.
The later gates may have arbitrary cancellations and excessive degrees. -/
theorem uniform_obstruction {m r : ℕ} (hm : 3 ≤ m) (hr : m^2 ≤ r) :
    ∃ q : MvPolynomial (Fin (r+1)) ℚ, q ≠ 0 ∧
      ∀ v ∈ exactOutputs m r, MvPolynomial.aeval v q = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
  obtain ⟨q,hq,ok⟩ := initial hr
  refine ⟨q, hq, ?_⟩
  rintro v ⟨_,p,k,hk,prog,ep,eqv⟩
  rw [show v = fun i : Fin (r+1) => p.coeff i from funext eqv]
  let u : Empty → ℝ := Empty.elim
  have h : spec u ([Polynomial.X] : Basis Empty) = [Polynomial.X] := by simp [spec]
  exact ok u _ p (by rw [h]; exact compatible_start)
    (by rw [h]; exact inputs_le) (Classify32.pad prog hk) ep

theorem D_lt_square {m : ℕ} (hm : 3 ≤ m) : D m < m^2 := by
  by_contra! h
  obtain ⟨q,nz,van⟩ := uniform_obstruction hm h
  exact nz ((D_greatest m).1 q van)

theorem d_lt_square {m : ℕ} (hm : 3 ≤ m) : d m < m^2 :=
  (d_le_D m).trans_lt (D_lt_square hm)

theorem deficit_positive {m : ℕ} (hm : 3 ≤ m) : 0 < SecondTerm.deficit m := by
  apply sub_pos.mpr
  exact_mod_cast d_lt_square hm

end
end MultiplicationBudget.FiveUpper
