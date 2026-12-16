import ParityGeneralBase
/-! # Bounded separator gives actual vanishing readout and hidden convergence -/
noncomputable section
namespace MAIS.CoinLine.ParityGeneral
open Mixed Finset Filter Real Set
open scoped Topology
open Parity (State a u sep dominated_increment convergence_of_increment sign_persistence)

variable {L : ℕ} {ε : ℝ}

theorem increasing_sep (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) : Monotone (ts Y) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := coord_zero_control (L:=L) hp he.le (ha n).le
  rw [← hy n] at h
  exact sub_nonneg.mp ((abs_nonneg _).trans h)

theorem price_control (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (n : ℕ) :
    |(u (Y (n+1))).2.1 - (u (Y n)).2.1| ≤ (L:ℝ) * (ts Y (n+1) - ts Y n) := by
  have h := abs_control (L:=L) hp he.le (ha n).le (B:=(L:ℝ)) (by positivity) (fun i => (p i:ℝ)) (by
    intro i
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    change (p i:ℝ) ≤ (L:ℝ)
    exact_mod_cast (encoded i).1)
  unfold ts
  rw [hy n]
  change |(u (Y n)).2.1 + η*a (Y n)*(∑ i ∈ live L (u (Y n)), flow ε (Y n) i * (p i:ℝ)) -
    (u (Y n)).2.1| ≤ _
  rw [add_sub_cancel_left]
  exact h

theorem coord_control (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (n : ℕ) :
    |(u (Y (n+1))).1 - (u (Y n)).1| ≤ 1 * (ts Y (n+1) - ts Y n) := by
  rw [one_mul]
  unfold ts
  rw [hy n]
  exact coord_zero_control (L:=L) hp he.le (ha n).le

theorem finite_hidden (hp : Epsilon ε) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (hb : BddAbove (range (ts Y))) :
    ∃ U : Hidden, Tendsto (fun n => u (Y n)) atTop (𝓝 U) := by
  have ht := tendsto_atTop_ciSup (increasing_sep hp he hy ha) hb
  obtain ⟨x,hx⟩ := convergence_of_increment (x:=fun n => (u (Y n)).1)
    ht zero_le_one (coord_control hp he hy ha)
  obtain ⟨s,hs⟩ := convergence_of_increment (x:=fun n => (u (Y n)).2.1)
    ht (B:=(L:ℝ)) (by positivity) (price_control hp he hy ha)
  have hc : Tendsto (fun n => (u (Y n)).2.2) atTop (𝓝 ((⨆ n, ts Y n) + s)) := by
    simpa only [ts,sep,sub_add_cancel] using ht.add hs
  exact ⟨_,hx.prodMk_nhds (hs.prodMk_nhds hc)⟩

theorem bounded_gates {Y : ℕ → State} {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n (i : Datum L), |g (u (Y n)) i| ≤ M := by
  obtain ⟨C,hC⟩ := hu.norm.bddAbove_range
  have hx (n : ℕ) : ‖u (Y n)‖ ≤ C := hC ⟨n,rfl⟩
  have hc := (norm_nonneg _).trans (hx 0)
  refine ⟨1+B L*C,by unfold B;positivity,?_⟩
  intro n i
  have h := hx n
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at h
  have h1 := mul_le_mul h.2.1 (show (p i:ℝ) ≤ (L:ℝ) by exact_mod_cast (encoded i).1)
    (Nat.cast_nonneg _) hc
  have h2 := mul_le_mul h.2.2 (show (c i:ℝ) ≤ (L:ℝ) by exact_mod_cast (encoded i).2.2.1)
    (Nat.cast_nonneg _) hc
  simp only [g,gate,x]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast]
  unfold B
  linarith only [h.1,h1,h2]
theorem read_increment (hp : Epsilon ε) (hL : 0 < L) {η M : ℝ} (he : 0 < η) (hM : 0 < M) {S : State}
    (h : ∀ i : Datum L, |g (u S) i| ≤ M) :
    |a (update L ε η S) - a S| ≤ η*M ∧
    |a (update L ε η S) - a S| ≤ η*M*diss L ε S := by
  let I := live L (u S)
  let R := ∑ i ∈ I, Mixed.residual ε S i
  have hb : R ≤ 1 := res_mass (hL) hp.1 hp.2 S (u S)
  have hd : R ≤ diss L ε S := sum_le_sum fun i _ => flux_lower hp S i
  have hh : |a (update L ε η S) - a S| ≤ η*M*R := by
    change |a S + η * (∑ i ∈ I, flow ε S i * g (u S) i) - a S| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_pos he,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ he.le
    apply le_trans (abs_sum_le_sum_abs _ _)
    unfold R
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [abs_mul ,abs_flow hp,mul_comm M]
    exact mul_le_mul_of_nonneg_left (h i) (res_pos hp.1 hp.2 S i).le
  have heM := (mul_pos he hM).le
  exact ⟨hh.trans (mul_le_of_le_one_right heM hb),hh.trans (mul_le_mul_of_nonneg_left hd heM)⟩

theorem read_control (hp : Epsilon ε) (hL : 0 < L) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) {M : ℝ} (hM : 0 < M)
    (hg : ∀ n (i : Datum L), |g (u (Y n)) i| ≤ M) (n : ℕ) :
    a (Y n) ≤ max (a (Y 0)) (1 + η*M) + M * (ts Y n - ts Y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1,h2⟩ := read_increment hp hL he hM (hg n)
    rw [← hy n] at h1 h2
    rcases le_or_gt (a (Y n)) 1 with hn|hn
    · have h0 := increasing_sep hp he hy ha (Nat.zero_le (n+1))
      exact le_add_of_le_of_nonneg
        (le_trans (by linarith [(abs_le.mp h1).2] : a (Y (n+1)) ≤ 1+η*M) (le_max_right _ _))
        (mul_nonneg hM.le (sub_nonneg.mpr h0))
    · have hs : ts Y (n+1) = ts Y n + η * a (Y n) * diss L ε (Y n) := by
        unfold ts; rw [hy,sep_step]
      have h0 : 0 ≤ η*M*diss L ε (Y n) := (abs_nonneg _).trans h2
      have hd := le_mul_of_one_le_left h0 hn.le
      rw [hs]
      linarith [(abs_le.mp h2).2]

theorem residual_lower (hp : Epsilon ε) {S : State} {M A : ℝ} (ha : 0 < a S)
    (hA : a S ≤ A) (hM : 0 < M) (hg : ∀ i : Datum L, |g (u S) i| ≤ M) (i : Datum L) :
    minWeight L ε / (1 + exp (A*M)) ≤ Mixed.residual ε S i := by
  have hf : f S (x i) ≤ A*M := by
    rw [f,Fin.sum_univ_one]
    change a S * max (g (u S) i) 0 ≤ _
    exact mul_le_mul hA (max_le ((abs_le.mp (hg i)).2) hM.le) (le_max_right _ _) (ha.le.trans hA)
  have he : label i * f S (x i) ≤ A*M := by
    unfold label
    split
    · rwa [one_mul]
    · rw [neg_one_mul]; rw [f,Fin.sum_univ_one]
      change -(a S*max (g (u S) i) 0) ≤ _
      linarith only [mul_nonneg ha.le (le_max_right (g (u S) i) 0),mul_nonneg (ha.le.trans hA) hM.le]
  unfold Mixed.residual
  apply le_trans (div_le_div_of_nonneg_right (weight_lb hp.2 i)
      (show 0 ≤ 1 + exp (A*M) by positivity))
  apply div_le_div_of_nonneg_left (weight_pos hp.1 hp.2 i).le (by positivity)
  exact add_le_add le_rfl (Real.exp_le_exp.mpr he)

attribute [local irreducible] live

theorem bounded_read_tends_zero (hp : Epsilon ε) (hL : 0 < L) {η : ℝ} (he : 0 < η) {Y : ℕ → State} (hy : motion L ε η Y)
    (ha : ∀ n, 0 < a (Y n)) (hl : ∀ n, (live L (u (Y n))).Nonempty)
    (hb : BddAbove (range (ts Y))) {U : Hidden} (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,hg⟩ := bounded_gates (L:=L) hu
  obtain ⟨D,hD⟩ := hb
  let A := max (a (Y 0)) (1+η*M) + M*(D-ts Y 0)
  have hA (n : ℕ) : a (Y n) ≤ A := by
    apply (read_control hp hL he hy ha hM hg n).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (show ts Y n ≤ D from hD ⟨n,rfl⟩) _) hM.le)
  let δ := minWeight L ε / (1 + exp (A*M))
  have hδ : 0 < δ := by
    have hh := hp.1
    have hh' : 0 < L := hL
    unfold δ minWeight
    positivity
  have hd (n : ℕ) : δ ≤ diss L ε (Y n) := by
    obtain ⟨i,hi⟩ := hl n
    refine (residual_lower hp (ha n) (hA n) hM (hg n) i).trans ((flux_lower hp (Y n) i).trans ?_)
    unfold diss
    exact single_le_sum (fun j _ => (res_pos hp.1 hp.2 (Y n) j).le.trans
      (flux_lower hp (Y n) j)) hi
  have ht := tendsto_atTop_ciSup (increasing_sep hp he hy ha) (show BddAbove (range (ts Y)) from ⟨D,hD⟩)
  have hlim : Tendsto (fun n => (ts Y (n+1) - ts Y n)/(η*δ)) atTop (𝓝 0) := by
    simpa only [sub_self,zero_div] using (((tendsto_add_atTop_iff_nat 1).mpr ht).sub ht).div_const (η*δ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun n => (ha n).le)
  intro n
  apply (le_div_iff₀ (mul_pos he hδ)).mpr
  unfold ts
  rw [hy n,sep_step,add_sub_cancel_left]
  linarith [mul_le_mul_of_nonneg_left (hd n) (mul_pos he (ha n)).le]


#print axioms finite_hidden
#print axioms bounded_read_tends_zero


end MAIS.CoinLine.ParityGeneral
