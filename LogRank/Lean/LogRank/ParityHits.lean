module

public import LogRank.EvenPanel

/-! When one label is prepended, only its own collisions and the old
positions losing singleton status can add to the hit count. At any
leaf at most one old position loses that status. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ParityGrid

open Finset Grid Signal FourTree LogRank.Positive
variable {n t m q u : ℕ}

theorem hits_cons (a : Rows t n q) (c : Rows m n q) (y : Label n q) :
    hits (Fin.cons y c) ≤ hits c + 2 * (spent a c y).card := by
  let fresh (i : Fin m) := univ.filter fun j => c i j = y j ∧ j ∉ overlap c i
  have hd : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) fresh := by
    intro i _ k _ hik
    refine Finset.disjoint_left.mpr fun j hi hk => ?_
    obtain ⟨_,hi',hn⟩ := mem_filter.mp hi
    obtain ⟨_,hk',_⟩ := mem_filter.mp hk
    exact hn (mem_filter.mpr ⟨mem_univ _,k,Ne.symm hik,hk'.trans hi'.symm⟩)
  have hf : ∑ i, (fresh i).card ≤ (spent a c y).card := by
    rw [← card_biUnion hd]
    apply card_le_card
    intro j hj
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    exact from_col a c y j i (mem_filter.mp hi).2.1
  have hz : (overlap (Fin.cons y c) 0).card ≤ (spent a c y).card := by
    apply card_le_card
    intro j hj
    obtain ⟨_,k,hk,he⟩ := mem_filter.mp hj
    cases k using Fin.cases with
    | zero => exact False.elim (hk rfl)
    | succ k =>
      rw [Fin.cons_succ,Fin.cons_zero] at he
      exact from_col a c y j k he
  have hs (i : Fin m) : (overlap (Fin.cons y c) i.succ).card ≤
      (overlap c i).card + (fresh i).card := by
    apply le_trans _ (card_union_le (overlap c i) (fresh i))
    apply card_le_card
    intro j hj
    by_cases ho : j ∈ overlap c i
    · exact mem_union_left _ ho
    obtain ⟨_,k,hk,he⟩ := mem_filter.mp hj
    cases k using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,Fin.cons_succ] at he
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he.symm,ho⟩)
    | succ k =>
      rw [Fin.cons_succ,Fin.cons_succ] at he
      exact (ho (mem_filter.mpr ⟨mem_univ _,k,fun h => hk (congrArg Fin.succ h),he⟩)).elim
  have hh := sum_le_sum (s := univ) fun i _ => hs i
  rw [sum_add_distrib] at hh
  unfold hits
  rw [Fin.sum_univ_succ]
  omega

theorem hits_step (a : Rows t n q) (c : Rows m n q) (hm : m ≤ t) (ht : 0 < t)
    (hq : alphabet n t (2*u) ≤ q) :
    avg (fun y : Label n q => ((4:ℝ)^u)^(hits (Fin.cons y c))) ≤
      ((4:ℝ)^u)^(hits c) * 2 := by
  have hh (y : Label n q) : ((4:ℝ)^u)^(hits (Fin.cons y c)) ≤
      ((4:ℝ)^u)^(hits c) * ((4:ℝ)^(2*u))^(spent a c y).card := by
    apply (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))
      (hits_cons a c y)).trans_eq
    rw [pow_add,pow_mul ((4:ℝ)^u) 2,← pow_mul (4:ℝ) u 2,Nat.mul_comm u 2]
  apply (avg_le hh).trans
  rw [avg_mul_left]
  exact mul_le_mul_of_nonneg_left (spent_moment a c hm ht hq) (by positivity)

theorem hits_prefix (a : Rows t n q) (hm : m ≤ t) (ht : 0 < t)
    (hq : alphabet n t (2*u) ≤ q) :
    avg (fun c : Rows m n q => ((4:ℝ)^u)^(hits c)) ≤ 2^m := by
  have hp := (alphabet_pos n (2*u) ht).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,hp⟩⟩
  induction m with
  | zero => simp [hits,avg_const]
  | succ m ih =>
    rw [avg_cons]
    apply (avg_le fun c => hits_step a c (by omega : m ≤ t) ht hq).trans
    rw [avg_mul_right,pow_succ]
    exact mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num)

theorem hits_moment (ht : 0 < t) (hq : alphabet n t (2*u) ≤ q) :
    avg (fun c : Rows t n q => ((4:ℝ)^u)^(hits c)) ≤ 2^t := by
  have hp := (alphabet_pos n (2*u) ht).trans_le hq
  exact hits_prefix (fun _ _ => ⟨0,hp⟩) le_rfl ht hq

end LogRank.ParityGrid
