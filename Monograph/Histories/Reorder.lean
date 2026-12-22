module

public import Histories.Swap

/-! Every delayed positive product is a genuine duplicate or moves back to one of the discarded strict histories. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


variable {i j a b : ℕ} {V : State} {p : Poly}

theorem doubled_degrees (run : Walk (inputs ℝ) (doubles 1 j) V) (hp : p ∈ V)
    (pos : 0 < p.natDegree) : ∃ k ≤ j, p.natDegree = 2^k := by
  induction j generalizing V with
  | zero =>
    obtain rfl := walk_nil_iff.mp run
    exact ⟨0,le_rfl,by have := inputs_bound _ hp; omega⟩
  | succ j ih =>
    rw [doubles_last,mul_one] at run
    obtain ⟨U,left,right⟩ := walk_append_iff.mp run
    obtain ⟨f,_,g,_,df,dg,_,tail⟩ := walk_cons_iff.mp right
    obtain rfl := walk_nil_iff.mp tail
    have bd : Bound U (2^j) := by simpa [doubles_length] using left.bound inputs_bound
    have eq : (f*g).natDegree=2^(j+1) := by
      rw [degree_sum f g (df.symm ▸ by positivity) (dg.symm ▸ by positivity),df,dg,pow_succ',two_mul]
    have big := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self j)
    have lim := ((bd.mono big.le).extend_one eq.le) _ hp
    rcases lim.eq_or_lt with h|h
    · exact ⟨j+1,le_rfl,h⟩
    obtain ⟨k,hk,de⟩ := ih left (small_factor bd (big.trans_eq eq.symm) hp (h.trans_eq eq.symm))
    exact ⟨k,by omega,de⟩

theorem delayed_degrees (pos : 0<a) (small : a+b ≤ 2^j)
    (pr : Reaches (inputs ℝ) (delayed j a b) p) :
    ∃ i k : ℕ, i≤k ∧ k<j ∧ a=2^i ∧ b=2^k := by
  obtain ⟨_,run,_⟩ := pr
  obtain ⟨_,left,right⟩ := walk_append_iff.mp run
  obtain ⟨f,hf,g,hg,rfl,rfl,ord,_⟩ := walk_cons_iff.mp right
  obtain ⟨i,_,di⟩ := doubled_degrees left hf pos
  obtain ⟨k,_,dk⟩ := doubled_degrees left hg (pos.trans_le ord)
  refine ⟨i,k,?_,?_,di,dk⟩
  · by_contra! bad
    have := Nat.pow_lt_pow_right (by decide : 1<2) bad
    omega
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0<2) bad
    omega

def unequalPairs : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

theorem unequal_checked : ∀ t ∈ unequalPairs,
    delayed t.2 (2^t.1) (2^t.2) ∈ table.map Prod.fst ∧
    delayed t.2 (2^t.1) (2^t.2) ∉ mainLabels := by decide +kernel

/- After exchanging the low product backwards, a pair of unequal
powers of two always gives a strict growth path outside A, B and C. -/
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
theorem unequal_index :
    ∀ t k : Fin 5, t < k →
      delayed k (2^t.val) (2^k.val) ∈ catalogue ∧
      delayed k (2^t.val) (2^k.val) ∉ mainLabels := by
  intro t k lt
  have pair : (t.val,k.val) ∈ unequalPairs := by simp [unequalPairs]; omega
  have mem := unequal_checked _ pair
  have eq : table.map Prod.fst = catalogue := by
    rw [←table_computed,List.map_map]
    exact List.map_id _
  rw [eq] at mem
  exact mem

/-- The second alternative preserves the unordered pair of each
multiplication, as well as all witnesses after the exchange. -/
theorem delayed_forms (hj : j≤5) (pos : 0<a) (small : a+b ≤ 2^j)
    (pr : Reaches (inputs ℝ) (delayed j a b) p) :
    (∃ i, 1 ≤ i ∧ i ≤ j ∧ a=2^(i-1) ∧ b=2^(i-1) ∧
        Reaches (inputs ℝ) (duplicate i i) p) ∨
    (∃ k < j, a < b ∧ b=2^k ∧ delayed k a b ∈ catalogue ∧
      delayed k a b ∉ mainLabels ∧ Reaches (inputs ℝ) (delayed k a b) p) := by
  obtain ⟨i,k,ik,kj,rfl,rfl⟩ := delayed_degrees pos small pr
  rcases ik.eq_or_lt with rfl|lt
  · exact .inl ⟨i+1,by omega,kj,rfl,rfl,duplicate_adjacent (by omega) kj hj pr⟩
  · obtain ⟨hc,skip⟩ := unequal_index ⟨i,by omega⟩ ⟨k,by omega⟩ (Fin.mk_lt_mk.mpr lt)
    have sm := Nat.pow_lt_pow_right (by decide : 1<2) lt
    obtain ⟨W,run,mem⟩ := pr
    exact .inr ⟨k,kj,sm,rfl,hc,skip,_,move_to_height kj.le hj pos (by omega) run,mem⟩

end
end MultiplicationBudget.Histories
