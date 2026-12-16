import ParityHistGroup
/-! Last guard in doubt. The strip test compares two *local* rows. The
word-level lift and the last-index decomposition are consequences. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

variable {C κ : ℝ} {P : Guard ι} {strip : ℝ → Set Plane}

def GuardsClose (D : Dynamics ι) (P : Guard ι) (C κ : ℝ) (strip : ℝ → Set Plane) :=
  ∀ a x z t, x ∈ slab D → z ∈ slab D → z.1 = 0 → t ∈ Icc 0 D.R →
    dist x z ≤ widthConst D C κ * t →
      (P a x ↔ P a z) ∨ z.2.2 ∈ strip t

def mark (D : Dynamics ι) (P : Guard ι) (strip : ℝ → Set Plane)
    (w : Fin n → ι) (r : ℝ) (v : Base) (j : Fin n) :=
  (run D w 0 v j.castSucc).2.2 ∈ strip (bound D r j.val) ∧ keep D P w 0 v (j.val+1)

theorem guard_at (L : Local D) (c : InverseControl D C κ)
    (hc : GuardsClose D P C κ strip)
    (e : EndData D r s y) {x : ListOf n} (h : path D w r s y x) (h' : path D w 0 s y z)
    (j : Fin n) :
    (P (w j) (x j.castSucc) ↔ P (w j) (z j.castSucc)) ∨
    (z j.castSucc).2.2 ∈ strip (bound D r j.val) := by
  obtain ⟨hb,ht,_⟩ := bounds D e.hr.1 j.val
  exact hc (w j) _ _ _ (h.1 j.castSucc) (h'.1 j.castSucc)
    (path_zero L (zero_end e) h' j.castSucc).1 ⟨hb,ht.trans e.hr.2⟩
    (path_dist L c e h h' j.castSucc)

theorem last_failure (bad : Fin n → Prop) (m : ℕ)
    (he : ∃ i, m ≤ i.val ∧ bad i) :
    ∃ i, m ≤ i.val ∧ bad i ∧ ∀ k : Fin n, i.val < k.val → ¬ bad k := by
  classical
  let S := Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ bad i)
  obtain ⟨i,h⟩ := he
  have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
  obtain ⟨hm,ht⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2
  refine ⟨S.max' hs,hm,ht,fun j hj hb => ?_⟩
  exact not_le_of_gt (show S.max' hs < j from hj)
    (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.trans hj.le,hb⟩))

theorem paired_end_guard (L : Local D) (c : InverseControl D C κ)
    (hc : GuardsClose D P C κ strip)
    {v t : Base} (hv : v ∈ clean D w r) (ht : t ∈ clean D w 0)
    (hh : term D w r v = term D w 0 t) (j : Fin n) :
    (P (w j) (run D w r v j.castSucc) ↔ P (w j) (run D w 0 t j.castSucc)) ∨
    (run D w 0 t j.castSucc).2.2 ∈ strip (bound D r j.val) := by
  have hz := clean_path ht
  rw [← hh] at hz
  exact guard_at L c hc hv.2 (clean_path hv) hz j

theorem real_to_ideal (L : Local D) (c : InverseControl D C κ)
    (hc : GuardsClose D P C κ strip)
    {v t : Base} (hv : v ∈ clean D w r) (ht : t ∈ clean D w 0)
    (hh : term D w r v = term D w 0 t) (m : ℕ)
    (ha : keep D P w r v m) :
    keep D P w 0 t m ∨ ∃ j : Fin n, m ≤ j.val ∧ mark D P strip w r t j := by
  classical
  by_cases h : keep D P w 0 t m
  · exact Or.inl h
  right
  unfold keep at h
  push_neg at h
  obtain ⟨j,hj,hb,hu⟩ := last_failure (fun i => ¬ P (w i) (run D w 0 t i.castSucc)) m h
  exact ⟨j,hj,(paired_end_guard L c hc hv ht hh j).resolve_left
    (fun he => hb (he.mp (ha j hj))),fun i hi => not_not.mp (hu i hi)⟩

theorem ideal_to_real (L : Local D) (c : InverseControl D C κ)
    (hc : GuardsClose D P C κ strip)
    {v t : Base} (hv : v ∈ clean D w r) (ht : t ∈ clean D w 0)
    (hh : term D w r v = term D w 0 t) (m : ℕ)
    (ha : keep D P w 0 t m) :
    keep D P w r v m ∨ ∃ j : Fin n, m ≤ j.val ∧ mark D P strip w r t j := by
  classical
  by_cases h : keep D P w r v m
  · exact Or.inl h
  right
  unfold keep at h
  push_neg at h
  obtain ⟨j,hj,hb⟩ := h
  exact ⟨j,hj,(paired_end_guard L c hc hv ht hh j).resolve_left
    (fun he => hb (he.mpr (ha j hj))),fun i hi => ha i (by omega)⟩

end MAIS.CoinLine.Parity.History

