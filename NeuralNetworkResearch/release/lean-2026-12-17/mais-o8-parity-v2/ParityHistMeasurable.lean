import ParityHistCells
/-! Borel events for the actual and copied finite histories. The slab
and local signs are sufficient; the endpoint-margin constraint is
eliminated on the patch. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory
open scoped ENNReal Classical
variable {C ξ : ℝ} {P : Guard ι} {strip : ℝ → Set Plane} {T : Set ℝ}
  {E : (Fin n → ι) → Set Base}

structure BorelData (D : Dynamics ι) (P : Guard ι) : Prop where
  branch : ∀ a, Measurable (image D a)
  arena : MeasurableSet (slab D)
  test : ∀ a, MeasurableSet {x | P a x}

theorem run_m (M : BorelData D P) (w : Fin n → ι) (r : ℝ) (i : Fin (n+1)) :
    Measurable (fun v => run D w r v i) := by
  induction i using Fin.induction with
  | zero =>
    simp only [run_zero]
    exact measurable_const.prodMk measurable_id
  | succ i hi =>
    simp only [run_succ]
    exact (M.branch _).comp hi

theorem keep_m (M : BorelData D P) (w : Fin n → ι) (r : ℝ) (J : ℕ) :
    MeasurableSet {v | keep D P w r v J} := by
  have h : {v | keep D P w r v J} =
      ⋂ i : Fin n, ⋂ (_ : J ≤ i.val), (fun v => run D w r v i.castSucc) ⁻¹' {x | P (w i) x} := by
    ext v
    simp only [Set.mem_setOf_eq,keep,Set.mem_iInter,Set.mem_preimage]
  rw [h]
  exact MeasurableSet.iInter (fun i => MeasurableSet.iInter
    (fun _ => (M.test _).preimage (run_m M w r i.castSucc)))

theorem all_m (M : BorelData D P) (w : Fin n → ι) (r : ℝ) :
    MeasurableSet {v | ∀ i, run D w r v i ∈ slab D} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter (fun i => M.arena.preimage (run_m M w r i))

theorem zero_clean_iff {v : Base} :
    v ∈ clean D w 0 ↔ ∀ i, run D w 0 v i ∈ slab D := by
  refine ⟨fun h => h.1,fun h => ⟨h,⟨⟨le_rfl,D.hR.le⟩,(h _).2.2,?_⟩⟩⟩
  simp only [zero_pow (show 2 ≠ 0 by decide),mul_zero,sub_zero,add_zero,Set.Icc_self]
  exact singleton_subset_iff.mpr (h (Fin.last n)).2.1

theorem cell_m (M : BorelData D P) (hr : Room D r T) (ht : MeasurableSet T) (w : Fin n → ι) :
    MeasurableSet (cell D P r T w) := by
  have h : cell D P r T w = {v | ∀ i, run D w r v i ∈ slab D} ∩
      ((fun v => (term D w r v).1) ⁻¹' T ∩ {v | keep D P w r v 0}) := by
    ext v
    exact ⟨fun hv => ⟨hv.1.1,hv.2⟩,fun hv =>
      ⟨⟨hv.1,⟨hr.1,(hv.1 (Fin.last n)).2.2,hr.2 _ hv.2.1⟩⟩,hv.2⟩⟩
  rw [h]
  exact (all_m M w r).inter ((ht.preimage (run_m M w r (Fin.last n)).snd.fst).inter
    (keep_m M w r 0))

theorem room_zero (hr : Room D r T) : Room D 0 T := by
  refine ⟨⟨le_rfl,D.hR.le⟩,fun s hs => ?_⟩
  have h := mul_nonneg D.hA (sq_nonneg r)
  simp only [zero_pow (show 2 ≠ 0 by decide),mul_zero,sub_zero,add_zero]
  exact (Icc_subset_Icc (sub_le_self _ h) (le_add_of_nonneg_right h)).trans (hr.2 _ hs)

theorem copy_m (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C ξ)
    (G : Cone D) (M : BorelData D P) (hr : Room D r T) (ht : MeasurableSet T)
    (w : Fin n → ι) : MeasurableSet (copyCell D P r T w) := by
  have hm := term_measurable (w:=w) (r:=r) L hk c G (cell_m M hr ht w) (fun _ h => h.1)
  have h : clean D w 0 = {v | ∀ i, run D w 0 v i ∈ slab D} := Set.ext fun _ => zero_clean_iff
  unfold copyCell
  rw [h]
  exact (all_m M w 0).inter (hm.preimage (run_m M w 0 (Fin.last n)).snd)

theorem marked_m (M : BorelData D P) (hstrip : ∀ u, MeasurableSet (strip u))
    (r : ℝ) (j : Fin n) (he : MeasurableSet (E w)) :
    MeasurableSet (marked D P strip r E j w) :=
  he.inter (((hstrip _).preimage (run_m M w 0 j.castSucc).snd.snd).inter
    (keep_m M w 0 (j.val+1)))

end MAIS.CoinLine.Parity.History

