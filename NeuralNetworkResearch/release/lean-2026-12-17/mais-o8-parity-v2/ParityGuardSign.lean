import ParityPairMask

/-! No limiting interchange of asymptotic masked sums: all signs are
    propagated using three scalar barriers with a common zero limit. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Length827Trap Filter
open scoped Topology

variable {P : ℕ → Prop} {f : ℕ → ℝ}

theorem guard_barrier (hp : ∀ n, P n → P (n+2))
    (hf : Tendsto f atTop (𝓝 0)) (hs : ∀ n, P n → f (n+2) ≤ f n) {n : ℕ} (hn : P n) :
    0 ≤ f n := by
  have h (k : ℕ) : P (2*k+n) ∧ f (2*k+n) ≤ f n := by
    induction k with
    | zero => simpa using hn
    | succ k ih =>
      rw [show 2*(k+1)+n = 2*k+n+2 by omega]
      exact ⟨hp _ ih.1,(hs _ ih.1).trans ih.2⟩
  have ht : Tendsto (fun k : ℕ => 2*k+n) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2*k+n by omega) tendsto_id
  exact le_of_tendsto (f:=fun k : ℕ => f (2*k+n)) (hf.comp ht) (Eventually.of_forall fun k => (h k).2)

theorem guard_sign {r : ℕ → ℝ} {w : ℕ → W}
    (hp : ∀ n, P n → P (n+2)) (hr : Tendsto r atTop (𝓝 0)) (hw : Tendsto w atTop (𝓝 0))
    (hs : ∀ n, P n → PairStep (r n) (r (n+1)) (r (n+2)) (w n) (w (n+1)) (w (n+2)))
    {n : ℕ} (hn : P n) {i : ℕ} (hi : 1 ≤ i) : 0 < lin (cut i) (w n) := by
  have h2 : Tendsto (fun j => (w j).2) atTop (𝓝 0) := hw.snd_nhds
  have h3 : Tendsto (fun j => 9500*r j - (w j).2) atTop (𝓝 0) := by
    simpa using (hr.const_mul 9500).sub h2
  have hco (j : ℕ) (hj : P j) : 0 < (w j).2 ∧ (w j).2 ≤ 9500*r j := by
    have h4 := guard_barrier hp h2 (fun k hk => (pair_coin (hs k hk)).1.le) (hp _ hj)
    have h5 := guard_barrier hp h3 (fun k hk => by
      linarith only [(pair_coin (hs k hk)).2]) hj
    exact ⟨h4.trans_lt (pair_coin (hs j hj)).1,sub_nonneg.mp h5⟩
  let b := fun j => min (0:ℝ) (lin (cut i) (w j))
  have hc : Continuous (lin (cut i)) := by unfold lin;fun_prop
  have h0 : lin (cut i) 0 = 0 := by simp [lin,cut]
  have hb : Tendsto b atTop (𝓝 0) := by
    simpa only [h0,min_self,Function.comp_def] using
      (tendsto_const_nhds (x:=(0:ℝ))).min (hc.continuousAt.tendsto.comp hw)
  have hc' (j : ℕ) (hj : P j) (he : lin (cut i) (w j) ≤ 0) :
      b (j+2) < lin (cut i) (w j) :=
    (min_le_right _ _).trans_lt (pair_missing (hs _ hj) (hco j hj).1 (hco j hj).2 hi he)
  have hb' (j : ℕ) (hj : P j) : b (j+2) ≤ b j := by
    by_cases he : lin (cut i) (w j) ≤ 0
    · exact le_min (min_le_left ..) (hc' j hj he).le
    · exact le_min (min_le_left ..) ((min_le_left ..).trans (le_of_not_ge he))
  by_contra! he
  exact (guard_barrier hp hb hb' (hp _ hn)).not_gt ((hc' n hn he).trans_le he)

end MAIS.CoinLine.Parity.Original
