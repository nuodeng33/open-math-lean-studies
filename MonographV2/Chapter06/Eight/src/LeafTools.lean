import CutState
import KernelSieve
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns MF25.ChapterSix.RealHistory
private def stepFee (R S:List ℕ) (h u k:ℕ) := min (fee R h u) (min (fee S h u) k)
private theorem fold_start (R S T:List ℕ) (h k:ℕ) : T.foldr (stepFee R S h) k ≤ k := by
  induction T with
  | nil => exact le_rfl
  | cons u t ih => exact (min_le_right ..).trans ((min_le_right ..).trans ih)
private theorem fold_top (R S T:List ℕ) (h k u:ℕ) (mem:u∈T) :
    T.foldr (stepFee R S h) k ≤ min (fee R h u) (fee S h u) := by
  induction T with
  | nil => simp at mem
  | cons v t ih =>
    rcases List.mem_cons.mp mem with rfl|hm
    · exact le_min (min_le_left ..) ((min_le_right ..).trans (min_le_left ..))
    · exact (min_le_right ..).trans ((min_le_right ..).trans (ih hm))
theorem cost_best (D:Finset ℕ) (a b z:ℕ) : fee56 D a b z ≤ best D a b z z :=
  fold_start _ _ _ _ _
private theorem early (D:Finset ℕ) (a b z k:ℕ) : best D a b z k ≤ ForcedHigh.price D a b z := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (min_le_right ..).trans ih
theorem cost_forced (D:Finset ℕ) (a b z:ℕ) : fee56 D a b z ≤ ForcedHigh.price D a b z :=
  (cost_best ..).trans (early ..)
theorem cost_basic (D:Finset ℕ) (a b z:ℕ) : fee56 D a b z ≤ gatePrice D a b z := by
  apply (cost_forced ..).trans
  have eq := ForcedHigh.distinct_row_price D a b z
  unfold ForcedHigh.price gatePrice
  apply min_le_min_right; omega
theorem cost_cut (D:Finset ℕ) (a b z u:ℕ) (hu:u<z) : fee56 D a b z ≤ cutFee D a b z u := by
  apply (cost_best ..).trans
  suffices hh: ∀ k, u<k → best D a b z k ≤ cutFee D a b z u from hh z hu
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases e:u=n
    · subst u;exact min_le_left ..
    · exact (min_le_right ..).trans (ih (by omega))
theorem cost_packed (D:Finset ℕ) (a b z u:ℕ) (hu:u∈firstK D a b ++ secondK D a b) :
    fee56 D a b z ≤ min (fee (firstK D a b) (D.card+1+(PackedBudget.highRows D a b z).card) u)
                       (fee (secondK D a b) (D.card+1+(PackedBudget.highRows D a b z).card) u) := by
  rw [fK,sK] at hu ⊢
  exact fold_top _ _ _ _ _ _ hu
theorem tab_basic (l:GateWord) : cash l ≤ gateSpent l := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih => obtain ⟨a,b,z⟩:=t;exact Nat.add_le_add ih (cost_basic ..)
theorem tab_cons {l:GateWord} {D:Finset ℕ} {m n a b z:ℕ} (pd:gatePivots l=D) (prior:cash l≤m)
    (fee:fee56 D a b z≤n) : cash ((a,b,z)::l) ≤ m+n := by
  rw [cash,pd];exact Nat.add_le_add prior fee
theorem leaf_mem {S : Finset GateWord} {l:GateWord} (hm:l∈S) : sieve S 0 l=true :=
  decide_eq_true (show endOK S l from Or.inl hm)
theorem leaf_budget {S:Finset GateWord} {l:GateWord} {n:ℕ} (hh:cash l≤n)
    (hb:n+((gatePivots l).filter fun i=>i≤56).card<57) : sieve S 0 l=true := by
  apply decide_eq_true; apply Or.inr;intro h
  have ha:=h.2.2.2.2;omega
theorem leaf_gram {S:Finset GateWord} {l:GateWord} {A B C a b z n:ℕ}
    (hh:cash l≤n) (ha:A<z) (hb:B<z)
    (hc:n+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22)<57) :
    sieve S 0 ((A,B,C)::(a,b,z)::l)=true := by
  apply decide_eq_true;apply Or.inr;intro h
  have he:=h.2.2.2.1 ha hb
  omega
theorem candidate_bad (a b z:ℕ) (l:GateWord)
    (hc:¬ candidate (secondK (gatePivots l) a b) z) : gpK ((a,b,z)::l)=false := by simp [gpK,hc]
theorem bad_more {l:GateWord} (t:Step) (hh:gpK l=false) : gpK (t::l)=false := by
  obtain ⟨a,b,z⟩:=t;simp [gpK,hh]
theorem leaf_bad {S:Finset GateWord} {l:GateWord} (hh:gpK l=false) : sieve S 0 l=true := by
  apply decide_eq_true;apply Or.inr;intro h
  rw [gpK_eq] at hh
  exact Bool.noConfusion (hh.symm.trans h.2.2.1)
#print axioms cost_packed
#print axioms leaf_gram
end MF25.ChapterSix.Table56
