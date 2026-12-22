module

public import HistoryIndex.Enumeration

/-! Computable parameter bounds for each canonical insertion. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

variable {j a b : ℕ} {p : Poly}

theorem constant_five (hj : j≤5) (pr : Tagged (delayed j 0 b) p) : Five p := by
  obtain ⟨⟨W,run,hp⟩,degree⟩ := pr
  obtain ⟨U,left,right⟩ := walk_append_iff.mp run
  obtain ⟨f,_,g,hg,df,_,_,rest⟩ := walk_cons_iff.mp right
  have red : f*g∈U := by
    rw [eq_C_of_natDegree_eq_zero df,←smul_eq_C_mul]
    exact U.smul_mem _ hg
  exact (remove_redundant left ⟨W,rest,hp⟩ red).five degree
    (by rw [List.length_append,doubles_length,doubles_length]; omega)

theorem overshoot_five (pos : 0<a) (high : 32<a+b) (pr : Tagged (delayed 5 a b) p) :
    Five p := by
  obtain ⟨⟨W,run,hp⟩,degree⟩ := pr
  obtain ⟨U,left,right⟩ := walk_append_iff.mp run
  obtain ⟨f,_,g,_,df,dg,ord,rest⟩ := walk_cons_iff.mp right
  obtain rfl := walk_nil_iff.mp rest
  have bound : Bound U 32 := by simpa [doubles_length] using left.bound inputs_bound
  have big : 32 < (f*g).natDegree := by
    rw [degree_sum f g (by omega) (by omega),df,dg]
    exact high
  exact ⟨U,left,small_factor bound big hp (degree.trans_lt big)⟩

def fee (j a b : ℕ) :=
  if a=0 ∨ 2^j<a+b then 25
  else if a=b then delayPrice (Nat.log 2 b+1)
  else min (delayPrice j) (bound (delayed (Nat.log 2 b) a b))

theorem extra_bound (ok : Extra j a b) :
    Covered (fee j a b) (Tagged (delayed j a b)) := by
  unfold fee
  split
  next red =>
    apply five_bound.mono
    intro p hp
    by_cases hz : a=0
    · subst a
      exact constant_five ok.pos hp
    have high := red.resolve_left hz
    obtain rfl := ok.low.resolve_left high.not_ge
    exact overshoot_five (by omega) high hp
  next hn =>
    have pos : 0<a := by omega
    have small : a+b≤2^j := by omega
    obtain ⟨i,k,ik,kj,rfl,rfl⟩ := delayed_degrees pos small ok.toFits.witness.1
    rw [Nat.log_pow (by decide : 1<2)]
    split
    next eq =>
      rw [eq]
      exact (duplicate_bound (by omega : 1≤k+1) kj ok.pos).mono (fun _ hp => hp.1)
    next ne =>
      have lt := lt_of_le_of_ne ik (fun eq => ne (by rw [eq]))
      have hj := ok.pos
      obtain ⟨hc,_⟩ := unequal_index ⟨i,by omega⟩ ⟨k,by omega⟩ (Fin.mk_lt_mk.mpr lt)
      change delayed k (2^i) (2^k) ∈ catalogue at hc
      have alt := (catalogue_bound hc).mono (Q:=Tagged (delayed j (2^i) (2^k))) (by
        rintro p ⟨⟨W,run,hp⟩,deg⟩
        have le := Nat.pow_lt_pow_right (by decide : 1<2) lt
        exact ⟨⟨W,move_to_height kj.le hj pos (by omega) run,hp⟩,deg⟩)
      rcases le_total (delayPrice j) (bound (delayed k (2^i) (2^k))) with l|l
      · rw [min_eq_left l]
        exact (delay_bound hj pos small).mono (fun _ hp => hp.1)
      rw [min_eq_right l]
      exact alt

end
end MultiplicationBudget.Histories.Index
