import ParityHistBox
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

theorem step_lip (L : Local D) (hk : 0 ≤ D.k) (e : EndData D r s y) (w : Fin n → ι)
    (x : ListOf n) (hx : x ∈ domain D n r s) (z : ListOf n) (hz : z ∈ domain D n r s) :
    gap D.θ D.w (step D w r s y x) (step D w r s y z) ≤ D.k * gap D.θ D.w x z := by
  let M := gap D.θ D.w x z
  have hm : 0 ≤ M := gap_nonneg D.ht D.hw x z
  have hx' (i : Fin (n+1)) := stage_slab D e i.val (hx i)
  have hz' (i : Fin (n+1)) := stage_slab D e i.val (hz i)
  have hc (i : Fin (n+1)) := close_gap D.ht D.hw x z i
  have hb (i : Fin n) := L.base (w i) _ _ (hx' i.castSucc) (hz' i.castSucc)
    _ (hc i.castSucc)
  apply (gap_le D.ht D.hw).mpr
  intro j
  have ht := D.ht
  have hw := D.hw
  change close D.w (D.k*M*D.θ^j.val) _ _
  constructor
  · induction j using Fin.cases with
    | zero =>
      simp only [step,Fin.cases_zero,dist_self]
      positivity
    | succ i =>
      simp only [step, Fin.cases_succ,Fin.val_succ,pow_succ]
      rw [mul_assoc D.k M,← mul_assoc M]
      exact (hb i).1
  · induction j using Fin.lastCases with
    | last =>
      simp only [step,Fin.lastCases_last,dist_self]
      constructor <;> positivity
    | cast i =>
      simp only [step,Fin.lastCases_castSucc]
      constructor
      · refine (dist_sub_sub_le _ _ _ _).trans ((add_le_add (hc i.succ).2.1 (hb i).2).trans ?_)
        change D.w * (M * D.θ^(i.val+1)) + D.w*((D.k-D.θ)*(M*D.θ^i.val)) ≤
          D.w * (D.k*M*D.θ^i.val)
        rw [pow_succ]; exact le_of_eq (by ring)
      · rw [mul_assoc D.k M]
        exact L.transverse (w i) ((x i.castSucc).1,(x i.castSucc).2.1,(x i.succ).2.2)
          ((z i.castSucc).1,(z i.castSucc).2.1,(z i.succ).2.2)
          ⟨(hx' i.castSucc).1,(hx' i.castSucc).2.1,(hx' i.succ).2.2⟩
          ⟨(hz' i.castSucc).1,(hz' i.castSucc).2.1,(hz' i.succ).2.2⟩ _
          (hc i.castSucc).1 (hc i.castSucc).2.1
          (by simpa only [Fin.val_succ,pow_succ,mul_assoc] using (hc i.succ).2.2)

end MAIS.CoinLine.Parity.History

