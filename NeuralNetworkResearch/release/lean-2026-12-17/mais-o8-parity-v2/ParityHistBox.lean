import ParityHistData
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

theorem rad_succ (L : Local D) (a : ι) {u : Row} (hu : u ∈ slab D)
    {i : ℕ} (he : u.1 ≤ bound D r i) :
    D.rad a u ∈ Icc 0 (bound D r (i+1)) := by
  rw [bound,pow_succ,←mul_assoc]
  exact ⟨(L.rad_maps a u hu).1, (L.rad_maps a u hu).2.trans
    (mul_le_mul_of_nonneg_right he D.hρ)⟩

theorem drift_prev (L : Local D) (a : ι) {u : Row} (hu : u ∈ slab D)
    {i : ℕ} (he : u.1 ≤ bound D r i)
    {t : ℝ} (ht : t ∈ Icc (s - band D r (i+1)) (s + band D r (i+1))) :
    t - D.drift a u ∈ Icc (s - band D r i) (s + band D r i) := by
  have h0 : 0 ≤ D.A * (1-D.ρ^2) := mul_nonneg D.hA
    (sub_nonneg.mpr (pow_le_one₀ D.hρ D.hρ1.le))
  have hc : |D.drift a u| ≤ band D r i - band D r (i+1) := by
    refine (L.drift_size a u hu).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.1.1 he 2) h0).trans ?_)
    unfold band bound
    rw [pow_succ]
    exact le_of_eq (by ring)
  obtain ⟨hd,hx⟩ := abs_le.mp hc
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

theorem box_map (L : Local D) (e : EndData D r s y) (w : Fin n → ι) :
    MapsTo (step D w r s y) (domain D n r s) (domain D n r s) := by
  intro z hz j
  have hs (i : Fin (n+1)) := stage_slab D e i.val (hz i)
  constructor
  · induction j using Fin.cases with
    | zero => simpa only [step, Fin.cases_zero,bound,Fin.val_zero,pow_zero,mul_one] using
        (show r ∈ Icc 0 r from ⟨e.hr.1,le_rfl⟩)
    | succ i =>
      simp only [step, Fin.cases_succ,Fin.val_succ]
      exact rad_succ L (w i) (hs i.castSucc) (hz i.castSucc).1.2
  · induction j using Fin.lastCases with
    | last =>
      simp only [step,Fin.lastCases_last]
      have hh := (bounds D e.hr.1 (Fin.last n).val).2.2.1
      exact ⟨⟨sub_le_self _ hh,le_add_of_nonneg_right hh⟩, e.hy⟩
    | cast i =>
      simp only [step,Fin.lastCases_castSucc]
      exact ⟨drift_prev L (w i) (hs i.castSucc) (hz i.castSucc).1.2 (hz i.succ).2.1,
        L.inv_maps (w i) _ ⟨(hs i.castSucc).1,(hs i.castSucc).2.1,(hs i.succ).2.2⟩⟩

theorem step_cont (L : Local D) (e : EndData D r s y) (w : Fin n → ι) :
    ContinuousOn (step D w r s y) (domain D n r s) := by
  have h (i : Fin (n+1)) : ContinuousOn (fun z : ListOf n => z i) (domain D n r s) :=
    (continuous_apply i).continuousOn
  have hsl (i : Fin (n+1)) : MapsTo (fun z : ListOf n => z i) (domain D n r s) (slab D) :=
    fun _ hz => stage_slab D e _ (hz i)
  apply continuousOn_pi.mpr
  intro j
  unfold step
  apply ContinuousOn.prodMk
  · induction j using Fin.cases with
    | zero => simp only [Fin.cases_zero]; exact continuousOn_const
    | succ i =>
      simp only [Fin.cases_succ]
      exact (L.rc _).comp (h _) (hsl _)
  · induction j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; exact continuousOn_const
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      apply ContinuousOn.prodMk
      · exact (h i.succ).snd.fst.sub ((L.sc (w i)).comp (h i.castSucc) (hsl _))
      · exact (L.xc (w i)).comp ((h i.castSucc).fst.prodMk
          ((h i.castSucc).snd.fst.prodMk (h i.succ).snd.snd))
          (fun _ hz => ⟨(hsl i.castSucc hz).1,(hsl i.castSucc hz).2.1,(hsl i.succ hz).2.2⟩)

end MAIS.CoinLine.Parity.History

