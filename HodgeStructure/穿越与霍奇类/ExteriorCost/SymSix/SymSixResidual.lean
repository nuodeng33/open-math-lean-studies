import SymSixLevels

namespace SymCost
open Finset

def Three (x : Vec 6) :=
  ∃ i j k, x i ≠ x j ∧ x i ≠ x k ∧ x j ≠ x k

variable {x : Vec 6} {v u : ℚ} {S : Finset (Vec 6)}

theorem opposite_card (x : Vec 6) (v : ℚ) :
    #(fibre (-x) v) = #(fibre x (-v)) := by
  congr 1
  ext i
  simp [neg_eq_iff_eq_neg]

theorem pair_bound (x : Vec 6) (e : u ≠ v) :
    #(fibre x u)+#(fibre x v) ≤ 6 := by
  have hh : Disjoint (fibre x u) (fibre x v) :=
    disjoint_left.mpr fun _ a b => e ((mem_fibre.mp a).symm.trans (mem_fibre.mp b))
  rw [← card_union_of_disjoint hh]
  simpa only [Fintype.card_fin] using card_le_univ (fibre x u ∪ fibre x v)

theorem central_opposite (hv : v ≠ 0) (h : #(fibre x v)=3) (e : #(fibre x (-v))=3) :
    Central x := by
  have hz : ∀ i, x i=v ∨ x i= -v := by
    have hd : Disjoint (fibre x v) (fibre x (-v)) := by
      apply disjoint_left.mpr
      intro i a b
      exact hv (by linarith only [mem_fibre.mp a,mem_fibre.mp b])
    have hc : fibre x v ∪ fibre x (-v) = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by
        rw [card_union_of_disjoint hd,h,e,card_univ,Fintype.card_fin])
    intro i
    simpa only [mem_union,mem_fibre] using
      (show i ∈ fibre x v ∪ fibre x (-v) by rw [hc];exact mem_univ _)
  rcases lt_or_gt_of_ne hv with hl|hl
  · refine ⟨fibre x (-v),cloud_iff.mpr e,?_⟩
    intro i
    rcases hz i with hi|hi
    · simp [vector,hi,show v ≠ -v by linarith,hl]
    · simp [vector,hi,hl]
  · refine ⟨fibre x v,cloud_iff.mpr h,?_⟩
    intro i
    rcases hz i with hi|hi
    · simp [vector,hi,hl]
    · simp [vector,hi,show -v ≠ v by linarith,hl]

theorem two_nonsingle (hr : Residual x) (ht : ¬Three x) :
    ∃ v u, v ≠ 0 ∧ v ≠ u ∧ (∀ i, x i=v ∨ x i=u) ∧
       2 ≤ #(fibre x v) ∧ 2 ≤ #(fibre x u) := by
  have hn : ∃ i j, x i ≠ x j := by
    by_contra! h
    exact hr.2 ⟨x 0,0,fun j _ => h j 0⟩
  obtain ⟨i,j,e⟩ := hn
  have hold (a b : Fin 6) (he : x a ≠ x b) (hv : x a ≠ 0) :
      ∃ v u, v ≠ 0 ∧ v ≠ u ∧ (∀ i, x i=v ∨ x i=u) ∧
        2 ≤ #(fibre x v) ∧ 2 ≤ #(fibre x u) := by
    have hz (k : Fin 6) : x k=x a ∨ x k=x b := by
      by_contra! h
      exact ht ⟨a,b,k,he,h.1.symm,h.2.symm⟩
    exact ⟨x a,x b,hv,he,hz,by
      by_contra! h;exact hr.2 (exceptional hz a rfl (by omega)),by
      by_contra! h;exact hr.2 (exceptional (fun k => (hz k).symm) b rfl (by omega))⟩
  by_cases hi : x i=0
  · exact hold j i e.symm (by rw [hi] at e;exact e.symm)
  · exact hold i j e hi

theorem residual_two (hr : Residual x) (ht : ¬Three x) (hs : HasSigns x S) :
    30 ≤ #S ∧ (#S ≤ 32 → ∃ A : Point 6, (#A=2 ∨ #A=4) ∧
      ∃ v u, (∀ i ∈ A, x i=v) ∧ (∀ i ∉ A, x i=u)) := by
  obtain ⟨v,u,hv,he,hw,h₁,h₂⟩ := two_nonsingle hr ht
  have hl := pair_bound x he
  have hdiff : #(fibre x v) ≠ #(fibre (-x) v) := by
    rw [opposite_card]
    intro e
    by_cases hu : u= -v
    · subst u
      have hd : fibre x (-v) = univ.filter fun i => ¬x i=v := by
        ext i
        rcases hw i with hi|hi <;> simp [hi,he,he.symm]
      have hsum : #(fibre x v)+#(fibre x (-v)) = 6 := by
        rw [hd,fibre,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
      exact hr.1 (central_opposite hv (by omega) (by omega))
    · have hz : fibre x (-v)=∅ := by
        ext i
        rcases hw i with hi|hi <;> simp [hi,hu,show v ≠ -v by intro e; apply hv; linarith]
      rw [hz,card_empty] at e
      omega
  have hc := count_both_signs hs v hdiff
  have hcase : #(fibre x v)=2 ∨ #(fibre x v)=3 ∨ #(fibre x v)=4 := by omega
  have hlow : 30 ≤ #S := by
    rcases hcase with h|h|h <;> rw [h] at hc <;> exact le_trans (by decide) hc
  refine ⟨hlow,fun hu => ⟨fibre x v,?_,v,u,fun _ h => mem_fibre.mp h,
    fun i h => (hw i).resolve_left (fun he => h (mem_fibre.mpr he))⟩⟩
  have hn : #(fibre x v)≠3 := by
    intro e
    rw [e] at hc
    exact (by decide : ¬2*Nat.choose 6 3 ≤32) (hc.trans hu)
  omega

end SymCost
