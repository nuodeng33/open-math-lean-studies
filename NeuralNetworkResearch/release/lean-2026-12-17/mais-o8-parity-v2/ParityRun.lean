import ParityDisplacement
/-! A single induction over the number of sites that become active.
    For each current term, the first occurrence of its own site allows
    an earlier subinterval with strictly fewer sites. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology
attribute [local irreducible] live

variable {η s M D W N : ℝ} {Y : ℕ → State} {l r : ℕ}

theorem run_est (he : 0 < η) (hD : 0 < D) (hm : 0 < M) (hw : 0 ≤ W) (hn : 0 ≤ N)
    (hy : motion η Y) (hs : Signs s) (h : l ≤ r) (hb : Band s M Y l r)
    (hc : Capped s (Y l) W)
    (h0 : ∀ i, l ≤ i → i < r → ∀ j ∈ live L (u (Y i)), -(2000000*N) ≤ g (u (Y l)) j) :
    time η Y r - time η Y l ≤
      10000000*(M/D+W+η*M+D*(bank η s Y r-bank η s Y l)+N) := by
  let T := time η Y r-time η Y l
  have ht : 0 ≤ T := sub_nonneg.mpr (time_mono he Y h)
  have hp : 0 ≤ bank η s Y r-bank η s Y l := sub_nonneg.mpr (bank_mono he s Y h)
  rcases ht.eq_or_lt with hT|hT
  · change T ≤ _
    rw [←hT]
    positivity
  let A := 3000000*η*M+2*(M/D+W+2000000*N)
  let H := 4000000*T*D
  let X := u (Y l)
  let F := fun n => A*time η Y n + H*bank η s Y n
  have hu : size (u (Y r)-X) - size (u (Y l)-X) ≤ F r-F l := by
    apply chain_le (f:=fun n => size (u (Y n)-X)) h
    intro i hi hi'
    unfold F X
    rw [hy i,add_sub_add_comm,←mul_sub,←mul_sub,dt,db]
    apply step_bound he hD hm hw hn ht hc (hb i hi hi').1 (hb i hi hi').2.2 (h0 i hi hi')
    intro j
    apply le_trans (trip he hy j hi)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (time_mono he Y hi'.le) _) (by norm_num)
  have hz : size (u (Y l)-X) = 0 := by simp [X,size]
  rw [hz,sub_zero] at hu
  have hd := distance_lower he hy h hs fun n h1 h2 => (hb n h1 h2).1
  have hq : T*T ≤ 2*(F r-F l) := by
    rw [←pow_two];exact hd.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hj : T ≤ 2*(A+4000000*D*(bank η s Y r-bank η s Y l)) := by
    apply le_of_mul_le_mul_left _ hT
    unfold F H at hq
    rw [add_sub_add_comm,←mul_sub,←mul_sub] at hq
    change T*T ≤ 2*(A*T+4000000*T*D*(bank η s Y r-bank η s Y l)) at hq
    linarith
  apply hj.trans
  unfold A
  linarith [div_pos hm hD,mul_pos he hm,mul_nonneg hD.le hp]

def Charge (η s M D W : ℝ) (Y : ℕ → State) (l r : ℕ) :=
  M/D+W+η*M+D*(bank η s Y r-bank η s Y l)

theorem charge_nn (he : 0 < η) (hD : 0 < D) (hm : 0 < M) (hw : 0 ≤ W)
    (h : l ≤ r) : 0 ≤ Charge η s M D W Y l r := by
  have hp := sub_nonneg.mpr (bank_mono he s Y h)
  unfold Charge
  positivity

private theorem finite_appearances (d : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {η s M D W : ℝ} {Y : ℕ → State} {l r : ℕ} {U : Finset Site}, 0 < η → 0 < D →
      0 < M → 0 ≤ W → motion η Y → Signs s → l ≤ r → Band s M Y l r →
      Capped s (Y l) W → U.card ≤ d → (∀ i, l ≤ i → i < r → live L (u (Y i)) ⊆ U) →
      time η Y r - time η Y l ≤ C * Charge η s M D W Y l r := by
  classical
  induction d with
  | zero =>
    refine ⟨10000000,by norm_num,?_⟩
    intro η s M D W Y l r U he hD hm hw hy hs h hb hc hd hU
    have hq := run_est he hD hm hw le_rfl hy hs h hb hc (by
      intro i hi hi' j hj
      exact False.elim ((card_pos.mpr ⟨j,hU i hi hi' hj⟩).not_ge hd))
    rw [add_zero] at hq
    exact hq
  | succ d ih =>
    obtain ⟨C,hC,ih⟩ := ih
    refine ⟨10000000*(1+C),by linarith,?_⟩
    intro η s M D W Y l r U he hD hm hw hy hs h hb hc hd hU
    let N := C * Charge η s M D W Y l r
    have hCp : 0 ≤ C := by linarith
    have hn : 0 ≤ N := mul_nonneg hCp (charge_nn he hD hm hw h)
    have hq : time η Y r - time η Y l ≤ 10000000*(Charge η s M D W Y l r + N) := by
      apply run_est he hD hm hw hn hy hs h hb hc
      intro i hi hi' j hj
      have ex : ∃ k, l ≤ k ∧ j ∈ live L (u (Y k)) := ⟨i,hi,hj⟩
      let b := Nat.find ex
      have hx : l ≤ b ∧ j ∈ live L (u (Y b)) := Nat.find_spec ex
      have hbi : b ≤ i := Nat.find_min' ex ⟨hi,hj⟩
      have hbr := hbi.trans hi'.le
      have he' : (U.erase j).card ≤ d := by
        rw [card_erase_of_mem (hU i hi hi' hj)];omega
      have hh := ih he hD hm hw hy hs hx.1 (hb.sub le_rfl hbr) hc he' (by
        intro k hk hk' t ht
        refine mem_erase.mpr ⟨?_,hU k hk (hk'.trans_le hbr) ht⟩
        rintro rfl
        exact Nat.find_min ex hk' ⟨hk,ht⟩)
      have hbn : time η Y b-time η Y l ≤ N := by
        apply hh.trans
        apply mul_le_mul_of_nonneg_left _ hCp
        unfold Charge
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sub_le_sub_right (bank_mono he s Y hbr) _) hD.le)
      have hp := gate_pos (S:=Y b) (i:=j) hx.2
      linarith [(abs_le.mp (trip he hy j hx.1)).2]
    unfold N at hq
    linarith

def ChargeOK (C : ℝ) : Prop :=
    ∀ {η s M D W : ℝ} {Y : ℕ → State} {l r : ℕ}, 0 < η → 0 < D →
      0 < M → 0 ≤ W → motion η Y → Signs s → l ≤ r → Band s M Y l r →
      Capped s (Y l) W → time η Y r - time η Y l ≤ C * Charge η s M D W Y l r

theorem all_appearances : ∃ C : ℝ, 1 ≤ C ∧ ChargeOK C := by
  obtain ⟨C,hC,h⟩ := finite_appearances (Fintype.card Site)
  refine ⟨C,hC,?_⟩
  intro η s M D W Y l r he hD hm hw hy hs hl hb hc
  exact h he hD hm hw hy hs hl hb hc card_univ.le (fun _ _ _ => subset_univ _)

end MAIS.CoinLine.Parity
