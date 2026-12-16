import ParityHistBands
/-! Drifting terminal bands shrink at the precise remaining drift;
hence the tested *initial* sets decrease, even while the terminal
coordinate moves, and the infinite intersection tests the true limit. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open MeasureTheory Filter
open scoped ENNReal NNReal Classical
variable [Fintype ι] {P : Guard ι} {T U : Set ℝ}

open scoped Topology
variable {a b : ℝ} {f : ℕ → Base → ℝ} {l : Base → ℝ} {v : Base}

theorem one_drift (L : Local D) (hf : agrees D P r f)
    (hv : v ∈ alive D P r (n+1)) :
    |f (n+1) v - f n v| ≤ band D r n - band D r (n+1) := by
  obtain ⟨w,h,hk⟩ := hv
  have hr (i : Fin (n+2)) : (run D w r v i).1 ≤ bound D r i.val := by
    induction i using Fin.induction with
    | zero => simp [run_zero,bound]
    | succ i hi =>
      rw [run_succ]
      exact (rad_succ L (w i) (h i.castSucc) hi).2
  have hc (i : Fin (n+1)) : run D (cut w (Nat.le_succ n)) r v i ∈ slab D := by
    rw [cut_run]; exact h _
  rw [hf _ w v h hk, hf n _ v hc (cut_keep (Nat.le_succ n) hk),cut_term]
  change |(run D w r v (Fin.last n).succ).2.1 -
    (run D w r v (Fin.last n).castSucc).2.1| ≤ _
  rw [run_succ]
  simp only [image,add_sub_cancel_left]
  let i := (Fin.last n).castSucc
  have h0 : 0 ≤ D.A * (1-D.ρ^2) := mul_nonneg D.hA
    (sub_nonneg.mpr (pow_le_one₀ D.hρ D.hρ1.le))
  refine (L.drift_size _ _ (h i)).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h i).1.1 (hr i) 2) h0).trans ?_)
  change D.A * (1-D.ρ^2) * (bound D r n)^2 ≤ _
  unfold band bound
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem band_antitone (L : Local D) (hf : agrees D P r f) (a b : ℝ) :
    Antitone (fun j => alive D P r j ∩ (f j) ⁻¹' window D r a b j) := by
  apply antitone_nat_of_succ_le
  intro j v hv
  have t := abs_le.mp (one_drift L hf hv.1)
  refine ⟨alive_anti D P r (Nat.le_succ j) hv.1,?_⟩
  have h : f (j+1) v ∈ window D r a b (j+1) := hv.2
  change f j v ∈ window D r a b j
  exact ⟨by linarith only [h.1,t.2],by linarith only [h.2,t.1]⟩

theorem long_drift (L : Local D) (hf : agrees D P r f)
    (hv : v ∈ forever D P r) {m : ℕ} (hj : n ≤ m) :
    |f m v - f n v| ≤ band D r n - band D r m := by
  induction m, hj using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have h := one_drift L hf (Set.mem_iInter.mp hv (m+1))
    exact (abs_sub_le (f (m+1) v) (f m v) (f n v)).trans
      ((add_le_add h ih).trans_eq (by ring))

theorem band_iff (L : Local D) (hf : agrees D P r f) {v : Base}
    (hv : v ∈ forever D P r)
    (ht : Tendsto (fun k => f k v) atTop (𝓝 (l v))) (a b : ℝ) :
    (∀ n, f n v ∈ window D r a b n) ↔ l v ∈ Icc a b := by
  constructor
  · intro h
    have hl := (band_limit D r).const_sub a
    have hu := (band_limit D r).const_add b
    rw [sub_zero] at hl
    rw [add_zero] at hu
    exact ⟨le_of_tendsto_of_tendsto hl ht (Eventually.of_forall fun n => (h n).1),
      le_of_tendsto_of_tendsto ht hu (Eventually.of_forall fun n => (h n).2)⟩
  · intro h n
    have hh := (band_limit D r).const_sub (band D r n)
    rw [sub_zero] at hh
    have hx : |l v-f n v| ≤ band D r n :=
      le_of_tendsto_of_tendsto (ht.sub_const (f n v)).abs hh
        ((eventually_ge_atTop n).mono (fun _ hm => long_drift L hf hv hm))
    exact ⟨by linarith only [h.1,(abs_le.mp hx).2],by linarith only [h.2,(abs_le.mp hx).1]⟩

end MAIS.CoinLine.Parity.History

