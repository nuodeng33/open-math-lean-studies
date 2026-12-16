import ParityBarrier
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

variable {C ρ δ M₀ M η s : ℝ} {Y : ℕ → State} {l r : ℕ} {S : State}

theorem signed_change (hy : motion η Y) (hs : Signs s) (i : ℕ) :
    s*a (Y (i+1))-s*a (Y i) = η*(P s (Y i)-P (-s) (Y i)) := by
  rw [hy i,G_step,←P_diff hs]
  ring

theorem band_floor (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 2000000*η ≤ ρ)
    (hm : M₀ ≤ M) (hy : motion η Y) (hs : Signs s) (hl : l ≤ r)
    (hb : Band s M Y l r) (hc : Capped s (Y l) (ρ*M)) :
    -M/8 ≤ s*a (Y r)-s*a (Y l) := by
  have hM : 0 < M := by linarith [h.base]
  have hd := h.pos
  have hr := h.small
  have hx := h.charge he (show (0:ℝ)<1 by norm_num) hM (mul_pos hr hM).le hy hs hl hb hc
  rw [Charge,div_one,one_mul] at hx
  have hu : bank η s Y r-bank η s Y l ≤
      (s*a (Y r)+2*δ*time η Y r)-(s*a (Y l)+2*δ*time η Y l) := by
    apply chain_le (g:=fun n => s*a (Y n)+2*δ*time η Y n) hl
    intro i hi hi'
    rw [db,add_sub_add_comm,signed_change hy hs,←mul_sub,dt]
    have hw := cap_all h he ht hm hy hs hi (hb.sub le_rfl hi'.le) hc
    have hv := wrong_upper (mul_pos hd hM).le hw
    have h0 := (hb i hi hi').2.1
    unfold τ
    linarith only [mul_le_mul_of_nonneg_left hv he.le,
      mul_le_mul_of_nonneg_left h0 (mul_nonneg (mul_pos he hd).le (R_nn (Y i)))]
  have hn := bank_mono he s Y hl
  have hq : 0 ≤ M+ρ*M+η*M+(bank η s Y r-bank η s Y l) := by
    have := sub_nonneg.mpr hn
    positivity
  have hu' := mul_le_mul_of_nonneg_right h.gain hq
  have hb' := mul_le_mul_of_nonneg_left hx hd.le
  have hv := mul_le_mul_of_nonneg_right h.max hM.le
  have hw := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith [h.max]) hM.le
  linarith only [hu,hu',hb',hv,hw,hn,hM]

theorem Signs.align_of_pos (hs : Signs s) (hp : 0 < s*a S) : Align s S := by
  refine ⟨hs,?_⟩
  rcases hs with h|h
  · rw [h] at hp ⊢
    rw [one_mul,abs_of_pos (by linarith)]
  · rw [h] at hp ⊢
    rw [abs_of_neg (by linarith)]; ring

theorem rise_cap (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hm : M₀ ≤ M) (hy : motion η Y) (ha : Align s (Y l))
    (hb : M₀/2 ≤ |a (Y l)|) (hm' : |a (Y l)| ≤ M)
    (hr : s*a (Y l) ≤ s*a (Y (l+1))) : Capped s (Y (l+1)) (ρ*M) := by
  have hρ := h.small
  have h0 : 0 < M₀ := by linarith [h.base]
  have hp : 0 ≤ η*(P s (Y l)-P (-s) (Y l)) :=
    (sub_nonneg.mpr hr).trans_eq (signed_change hy ha.1 l)
  have hq : P (-s) (Y l) ≤ P s (Y l) := sub_nonneg.mp (nonneg_of_mul_nonneg_right hp he)
  intro i hi
  have hx : g (u (Y l)) i ≤ ρ*M/2 := by
    rcases le_or_gt (g (u (Y l)) i) 0 with hv|hv
    · exact hv.trans (half_pos (mul_pos hρ (h0.trans_le hm))).le
    apply le_of_mul_le_mul_left _ (mul_pos (show 0 < |a (Y l)| by linarith) fee_pos)
    have hu := (mul_le_mul_of_nonneg_left ((wrong_lower ha hi hv).trans hq)
      (abs_nonneg (a (Y l)))).trans (correct_le ha)
    have hj := mul_le_mul hb hm h0.le (abs_nonneg _)
    linarith only [hu,h.scale,h.unit,mul_le_mul_of_nonneg_left hj (mul_pos hρ fee_pos).le]
  have hy' := (abs_le.mp (trip he hy i (Nat.le_succ l))).2
  rw [dt] at hy'
  linarith only [hx,hy',τ_le he hm',mul_le_mul_of_nonneg_right ht (h0.trans_le hm).le]

theorem high_stays (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hs : Align s (Y l)) (hm : M₀ ≤ |a (Y l)|)
    (hc : Capped s (Y l) (ρ*|a (Y l)|)) :
    ∀ n, l ≤ n → M₀/2 ≤ s*a (Y n) := by
  classical
  have h0 : 0 < M₀ := by linarith [h.base]
  by_contra! h'
  let r := Nat.find h'
  have hx : l ≤ r ∧ s*a (Y r) < M₀/2 := Nat.find_spec h'
  have hl : l < r := lt_of_le_of_ne hx.1 (by
    intro e
    have ht' := hx.2
    rw [←e,hs.read] at ht'
    linarith)
  have hb (k : ℕ) (hk : l ≤ k) (hk' : k < r) : M₀/2 ≤ s*a (Y k) :=
    le_of_not_gt fun hv => Nat.find_min h' hk' ⟨hk,hv⟩
  have ha (k : ℕ) (hk : l ≤ k) (hk' : k < r) : Align s (Y k) :=
    hs.1.align_of_pos ((half_pos h0).trans_le (hb k hk hk'))
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Ico l r) (fun i => |a (Y i)|) (nonempty_Ico.mpr hl)
  obtain ⟨hlj,hjr⟩ := mem_Ico.mp hj
  let M := |a (Y j)|
  have maxM (k : ℕ) (hk : l ≤ k) (hk' : k < r) : |a (Y k)| ≤ M :=
    hmax k (mem_Ico.mpr ⟨hk,hk'⟩)
  have hM := hm.trans (maxM l le_rfl hl)
  have hu : s*a (Y j) = M := (ha j hlj hjr).read
  have hcap : Capped s (Y j) (ρ*M) := by
    rcases hlj.eq_or_lt with h1|h1
    · subst l; exact hc
    · have hu' := ha (j-1) (by omega) (by omega)
      have hx' := hb (j-1) (by omega) (by omega)
      have hv' := maxM (j-1) (by omega) (by omega)
      have heq : j-1+1=j := by omega
      have hv : s*a (Y (j-1)) ≤ s*a (Y (j-1+1)) := by rw [heq,hu,hu'.read];exact hv'
      simpa only [heq] using rise_cap h he ht hM hy hu' (by rwa [hu'.read] at hx') hv' hv
  have hbound (k : ℕ) (hk : j ≤ k) (hk' : k ≤ r) : M/2 ≤ s*a (Y k) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hband : Band s M Y j k := by
        intro i hi hi'
        have h₀ := hlj.trans hi
        have h₁ := hi'.trans_le hk'
        have ha' := ha i h₀ h₁
        refine ⟨ha',?_, maxM i h₀ h₁⟩
        rw [←ha'.read]
        exact ih i hi' hi h₁.le
      linarith [band_floor h he (by linarith) hM hy hs.1 hk hband hcap]
  linarith [hbound r hjr.le le_rfl,hx.2]

end MAIS.CoinLine.Parity
