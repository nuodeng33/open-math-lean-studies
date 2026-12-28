module

public import Connections.UniformUpper
import all Connections.UniformUpper
import all Connections.FiveUpper
import all MatrixCertificates.MultiplicationClassifyResult
import all MatrixCertificates.MultiplicationClassifyStart

/-! After the corrected first three gates, low-dimensional branches need
no degree analysis. The other branches below must strictly increase the
last degree or fail the remaining degree bound. At the leaf compare with every old pivot, so readout can
cancel the last product. -/

public section

namespace MultiplicationBudget.FiveUpper
open Polynomial MultiplicationBudget.Normal SparseGate RationalChart AlgebraicBoundary
open Symbolic (New GapArgs)
open Classify32 (genericCost)
noncomputable section

private def pass (r : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, ds, c => decide (c + ds.length ≤ r ∨ r ∉ ds)
  | n+1, ds, c =>
    (List.range ds.length).all fun i =>
    (List.range ds.length).all fun j =>
      let z := PivotCount.deg ds ⟨i,j⟩
      let k := c + (i-1) + (j-1)
      if k + genericCost n ds.length ≤ r then true else
      if ds.getLast?.getD 0 < z then pass r n (ds ++ [z]) k else decide (2^n * ds.getLast?.getD 0 < r)

private def third_pass (n r : ℕ) (ds : List ℕ) (c : ℕ) : Bool :=
  decide (∀ i j : Fin 4, 4 < PivotCount.deg ds ⟨i,j⟩ →
    pass r n (ds ++ [PivotCount.deg ds ⟨i,j⟩])
      (c + (gaps (changeHeight ds i j) ds).card) = true)

private def accepts (n r : ℕ) : Bool :=
  decide (genericCost n 4 ≤ r ∧ third_pass n r [0,1,2,3] 0 = true ∧
    third_pass n r [0,1,2,4] 1 = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem witnesses : accepts 4 47 = true ∧ accepts 4 48 = true ∧
    accepts 5 62 = true ∧ accepts 5 63 = true := by
  decide +kernel

private theorem four_witnesses : accepts 1 13 = true ∧ accepts 1 14 = true ∧
    accepts 1 15 = true := by
  decide +kernel

private theorem pass_sound (n : ℕ) {r : ℕ} :
    ∀ {α : Type} [Fintype α] (bs : Basis α) (ds : List ℕ),
      ds.length = bs.length+1 → pass r n ds (Fintype.card α) = true → Covered bs ds n r := by
  induction n with
  | zero =>
    intro α _ bs ds len h
    rcases (of_decide_eq_true h) with small | absent
    · obtain ⟨q,hq,ok⟩ := terminal_relation r bs (by omega)
      refine ⟨q,hq,?_⟩
      intro u V p _ inc prog _
      cases prog with | finish hp => exact ok _ _ (inc hp)
    · refine ⟨1,one_ne_zero,?_⟩
      intro u V p comp inc prog ep
      cases prog with
      | finish hp => exact False.elim (absent (ep ▸ comp.span_degree_mem (inc hp)))
  | succ n ih =>
    intro α _ bs ds len h
    apply split_all
    intro i j hi hj
    let z := PivotCount.deg ds ⟨i,j⟩
    let k := Fintype.card α + (i-1) + (j-1)
    have card : Fintype.card (New α i j) = k := by simp [New,k,Nat.add_assoc]
    have size : (addGate bs i j).length = ds.length := by simp [addGate,liftBasis,len]
    rw [pass, List.all_eq_true] at h
    have h' := h i (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h'
    have t := h' j (List.mem_range.mpr (by omega))
    change (if k + genericCost n ds.length ≤ r then true else
      if ds.getLast?.getD 0 < z then pass r n (ds ++ [z]) k else decide (2^n * ds.getLast?.getD 0 < r)) = true at t
    by_cases cheap : k + genericCost n ds.length ≤ r
    · obtain ⟨q,hq,hv⟩ := generic_budget r n (addGate bs i j) (by rw [card,size]; omega)
      refine ⟨q,hq,?_⟩
      intro w xs ys V p hx hy _ inc prog _
      obtain ⟨v,hv'⟩ := gate_reproduces bs i j w xs ys hx hy
      exact hv v V p (by rwa [hv']) prog
    rw [ite_eq_right cheap] at t
    by_cases grow : ds.getLast?.getD 0 < z
    case neg =>
      rw [ite_eq_right grow] at t
      have bound := of_decide_eq_true t
      refine ⟨1,one_ne_zero,?_⟩
      intro w xs ys V p _ _ comp inc prog ep
      have low := remaining_bound prog (ds.getLast?.getD 0) (fun _ hv =>
        comp.product_span_bound (by simpa only [length_spec] using hi)
          (by simpa only [length_spec] using hj) xs ys (le_of_not_gt grow) (inc hv))
      omega
    rw [ite_eq_left grow] at t
    obtain ⟨q,hq,hv⟩ := ih (addGate bs i j) (ds++[z]) (by simp [size]) (by rwa [card])
    refine ⟨q,hq,?_⟩
    intro w xs ys V p hx hy comp inc prog deg
    obtain ⟨v,he⟩ := gate_reproduces bs i j w xs ys hx hy
    apply hv v V p _ _ prog deg
    · rw [he]
      exact comp.product_compat (by simpa only [length_spec] using hi)
        (by simpa only [length_spec] using hj) xs ys grow
    · rwa [he]

private theorem third_sound {α : Type} [Fintype α] {bs : Basis α} {ds : List ℕ} {n r : ℕ}
    (len : bs.length = 3) (len' : ds.length = 4) (bound : ds.getLast?.getD 0 ≤ 4)
    (cheap : genericCost n 4 ≤ r) (h : third_pass n r ds (Fintype.card α) = true) :
    Covered bs ds (n+1) r := by
  apply split_all
  intro i j hi hj
  by_cases low : PivotCount.deg ds ⟨i,j⟩ ≤ 4
  · apply to_std hi hj bound low
    obtain ⟨q,hq,ok⟩ := generic_budget r n (std 4) (by
      change Fintype.card Empty + genericCost n 4 < r+1
      simpa using Nat.lt_succ_of_le cheap)
    exact ⟨q,hq,fun u V p _ inc prog _ => ok u V p inc prog⟩
  apply sparse_step hi hj (bound.trans_lt (lt_of_not_ge low))
  apply pass_sound
  · simp [len, len', sparseGate, liftBasis]
  · have t := (of_decide_eq_true h) ⟨i, by omega⟩ ⟨j, by omega⟩ (lt_of_not_ge low)
    simpa only [GapArgs, Fintype.card_sum, Fintype.card_coe] using t

private theorem early {n r : ℕ} (h : accepts n r = true) :
    Covered ([Polynomial.X] : Basis Empty) [0,1] (n+3) r := by
  obtain ⟨cheap,left,right⟩ := of_decide_eq_true h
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
    exact third_sound rfl rfl (by decide) cheap (by rw [Fintype.card_empty]; exact left)
  have ij : i = 2 ∧ j = 2 := by
    interval_cases i <;> interval_cases j <;> first | decide | exact False.elim (low (by decide))
  obtain ⟨rfl,rfl⟩ := ij
  apply sparse_step hi hj (by decide)
  apply third_sound rfl rfl (by decide) cheap
  rw [show Fintype.card (GapArgs Empty (Classify32.pdegs 2) 2 2) = 1 by decide +kernel]
  exact right

private theorem fails {n r : ℕ} (h : accepts n r = true) : ¬ NoIdentity (n+3) r := by
  intro ind
  obtain ⟨q,hq,ok⟩ := early h
  apply hq
  apply ind
  rintro v ⟨_,p,k,hk,prog,ep,eqv⟩
  rw [show v = fun i : Fin (r+1) => p.coeff i from funext eqv]
  let u : Empty → ℝ := Empty.elim
  have s : spec u ([Polynomial.X] : Basis Empty) = [Polynomial.X] := by simp [spec]
  exact ok u _ p (by rw [s]; exact compatible_start)
    (by rw [s]; exact inputs_le) (Classify32.pad prog hk) ep

theorem four_algebraic_le : D 4 ≤ 12 := by
  have upper := D_lt_square (m := 4) (by decide)
  have mem : NoIdentity 4 (D 4) := (D_greatest 4).1
  by_contra! h
  rcases (show D 4 = 13 ∨ D 4 = 14 ∨ D 4 = 15 by omega) with eq | eq | eq
  · rw [eq] at mem
    exact fails four_witnesses.1 mem
  · rw [eq] at mem
    exact fails four_witnesses.2.1 mem
  · rw [eq] at mem
    exact fails four_witnesses.2.2 mem

theorem seven_algebraic_le : D 7 ≤ 46 := by
  have upper := D_lt_square (m := 7) (by decide)
  have mem : NoIdentity 7 (D 7) := (D_greatest 7).1
  by_contra! h
  rcases (show D 7 = 47 ∨ D 7 = 48 by omega) with eq | eq
  · rw [eq] at mem
    exact fails witnesses.1 mem
  · rw [eq] at mem
    exact fails witnesses.2.1 mem

theorem eight_algebraic_le : D 8 ≤ 61 := by
  have upper := D_lt_square (m := 8) (by decide)
  have mem : NoIdentity 8 (D 8) := (D_greatest 8).1
  by_contra! h
  rcases (show D 8 = 62 ∨ D 8 = 63 by omega) with eq | eq
  · rw [eq] at mem
    exact fails witnesses.2.2.1 mem
  · rw [eq] at mem
    exact fails witnesses.2.2.2 mem

end
end MultiplicationBudget.FiveUpper
