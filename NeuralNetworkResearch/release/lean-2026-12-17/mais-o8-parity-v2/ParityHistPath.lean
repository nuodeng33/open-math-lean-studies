import ParityHistLip
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

theorem path_bounds (L : Local D) (e : EndData D r s y) (h : path D w r s y z) :
    z ∈ domain D n r s := by
  obtain ⟨hm,hr,hs,hz⟩ := h
  have b (i : Fin (n+1)) : (z i).1 ∈ Icc 0 (bound D r i.val) := by
    induction i using Fin.induction with
    | zero => simpa only [hr,bound,Fin.val_zero,pow_zero,mul_one] using
        (show r ∈ Icc 0 r from ⟨e.hr.1,le_rfl⟩)
    | succ i hi =>
      rw [hz i]
      exact rad_succ L (w i) (hm i.castSucc) hi.2
  intro i
  refine ⟨b i,?_,(hm i).2.2⟩
  induction i using Fin.reverseInduction with
  | last =>
    rw [hs]
    have h := (bounds D e.hr.1 (Fin.last n).val).2.2.1
    exact ⟨sub_le_self _ h, le_add_of_nonneg_right h⟩
  | cast i hi =>
    have h := drift_prev L (w i) (hm i.castSucc) (b i.castSucc).2 hi
    rw [hz i] at h
    simp only [image,add_sub_cancel_right] at h
    exact h

theorem path_fixed (L : Local D) (e : EndData D r s y) :
    path D w r s y z ↔ z ∈ domain D n r s ∧ step D w r s y z = z := by
  constructor
  · intro hp
    refine ⟨path_bounds L e hp,?_⟩
    obtain ⟨hm,hr,hs,hz⟩ := hp
    funext j
    apply Prod.ext
    · induction j using Fin.cases with
      | zero => simp only [step,Fin.cases_zero,hr]
      | succ i => simp only [step,Fin.cases_succ,hz i,image]
    · induction j using Fin.lastCases with
      | last => simp only [step, Fin.lastCases_last,hs]
      | cast i =>
        have he := (hm i.succ).2.2
        rw [hz i] at he
        simp only [step,Fin.lastCases_castSucc,hz i,image,add_sub_cancel_right]
        exact Prod.ext rfl (L.left (w i) _ (hm i.castSucc) he)
  · rintro ⟨hd,hh⟩
    have hm (i : Fin (n+1)) := stage_slab D e i.val (hd i)
    refine ⟨hm,?_,?_,?_⟩
    · simpa only [step,Fin.cases_zero] using (congrArg Prod.fst (congrFun hh 0)).symm
    · simpa only [step,Fin.lastCases_last] using
        (congrArg Prod.snd (congrFun hh (Fin.last n))).symm
    · intro i
      have ha := (congrArg Prod.fst (congrFun hh i.succ)).symm
      have hb := (congrArg Prod.snd (congrFun hh i.castSucc)).symm
      simp only [step,Fin.cases_succ] at ha
      simp only [step,Fin.lastCases_castSucc] at hb
      have hs := congrArg Prod.fst hb
      have ht := congrArg Prod.snd hb
      change (z i.castSucc).2.1 = (z i.succ).2.1 - _ at hs
      change (z i.castSucc).2.2 = D.inv (w i) _ at ht
      refine Prod.ext ha (Prod.ext (eq_sub_iff_add_eq.mp hs).symm ?_)
      have h := L.right (w i) ((z i.castSucc).1,(z i.castSucc).2.1,(z i.succ).2.2)
        ⟨(hm i.castSucc).1,(hm i.castSucc).2.1,(hm i.succ).2.2⟩
      change D.F (w i) ((z i.castSucc).1,(z i.castSucc).2.1,D.inv (w i) _) =
        (z i.succ).2.2 at h
      rw [← ht] at h
      exact h.symm

theorem inverse_exists_unique (L : Local D) (hk : 0 ≤ D.k) (e : EndData D r s y)
    (w : Fin n → ι) : ∃! z, path D w r s y z := by
  simp only [path_fixed L e]
  exact unique_fixed D.ht D.hw D.hk (compact_domain D n r s) (nonempty_domain D n e)
    (box_map L e w) (step_cont L e w) (step_lip L hk e w)

end MAIS.CoinLine.Parity.History

