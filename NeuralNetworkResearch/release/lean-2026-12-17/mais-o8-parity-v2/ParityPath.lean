import ParityFlux
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

def τ (η : ℝ) (S : State) := η*|a S| * R S
def time (η : ℝ) (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, τ η (Y i)
def bank (η s : ℝ) (Y : ℕ → State) (n : ℕ) := ∑ i ∈ range n, η * P s (Y i)
def Band (s M : ℝ) (Y : ℕ → State) (l r : ℕ) :=
  ∀ k, l ≤ k → k < r → Align s (Y k) ∧ M/2 ≤ |a (Y k)| ∧ |a (Y k)| ≤ M

variable {η s M : ℝ} {Y : ℕ → State} {l r : ℕ}

theorem τ_nn (he : 0 < η) (S : State) : 0 ≤ τ η S :=
  mul_nonneg (mul_nonneg he.le (abs_nonneg _)) (R_nn _)

theorem τ_le (he : 0 < η) {S : State} (h : |a S| ≤ M) : τ η S ≤ η*M :=
  (mul_le_of_le_one_right (mul_nonneg he.le (abs_nonneg _)) (R_le S)).trans
    (mul_le_mul_of_nonneg_left h he.le)

theorem dt (η : ℝ) (Y : ℕ → State) (n : ℕ) : time η Y (n+1) - time η Y n = τ η (Y n) := by
  rw [time,time,sum_range_succ,add_sub_cancel_left]

theorem db (η s : ℝ) (Y : ℕ → State) (n : ℕ) :
    bank η s Y (n+1) - bank η s Y n = η*P s (Y n) := by
  rw [bank,bank,sum_range_succ,add_sub_cancel_left]

theorem time_mono (he : 0 < η) (Y : ℕ → State) : Monotone (time η Y) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [dt]; exact τ_nn he _)

theorem bank_mono (he : 0 < η) (s : ℝ) (Y : ℕ → State) : Monotone (bank η s Y) :=
  monotone_nat_of_le_succ fun n => sub_nonneg.mp (by rw [db]; exact mul_nonneg he.le (P_nn _ _))

theorem Band.sub (h : Band s M Y l r) {i j : ℕ} (hi : l ≤ i) (hj : j ≤ r) : Band s M Y i j :=
  fun k h₁ h₂ => h k (hi.trans h₁) (h₂.trans_le hj)

theorem time_sep (he : 0 < η) (hy : motion η Y) (hl : l ≤ r)
    (h : ∀ k, l ≤ k → k < r → Align s (Y k)) :
    time η Y r-time η Y l ≤ s*sep (u (Y r))-s*sep (u (Y l)) := by
  apply chain_le (g:=fun n => s*sep (u (Y n))) hl
  intro n hn hn'
  rw [dt,hy n,sep_step,←mul_sub,add_sub_cancel_left]
  rw [show s*(η*a (Y n)*diss (Y n)) = η*(s*a (Y n))*diss (Y n) by ring,(h n hn hn').read]
  exact mul_le_mul_of_nonneg_left (R_diss _) (by positivity)

theorem distance_lower (he : 0 < η) (hy : motion η Y) (hl : l ≤ r) (hs : Signs s)
    (h : ∀ k, l ≤ k → k < r → Align s (Y k)) :
    (time η Y r-time η Y l)^2 ≤ 2*size (u (Y r)-u (Y l)) := by
  have hx := pow_le_pow_left₀ (sub_nonneg.mpr (time_mono he Y hl)) (time_sep he hy hl h) 2
  rw [←mul_sub,mul_pow,show s^2=1 by rw [pow_two,hs.sq],one_mul] at hx
  apply hx.trans
  simp only [sep,size,Prod.fst_sub,Prod.snd_sub]
  linarith [sq_nonneg ((u (Y r)).1-(u (Y l)).1),
    sq_nonneg ((u (Y r)).2.1-(u (Y l)).2.1+((u (Y r)).2.2-(u (Y l)).2.2))]

theorem axis_cap (he : 0 < η) (S : State) (f : Site → ℝ) {H : ℝ} (hf : ∀ i, |f i| ≤ H) :
    |η*a S*∑ i ∈ live L (u S), flow S i * f i| ≤ H*τ η S := by
  have h : |∑ i ∈ live L (u S), flow S i * f i| ≤ R S*H := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    rw [R,sum_mul]
    apply sum_le_sum
    intro i _
    rw [abs_mul,abs_flow]
    exact mul_le_mul_of_nonneg_left (hf i) (β_pos _ _).le
  rw [abs_mul,abs_mul,abs_of_pos he,τ,mul_comm H, mul_assoc (η*|a S|)]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg he.le (abs_nonneg _))

theorem trip (he : 0 < η) (hy : motion η Y) (i : Site) (h : l ≤ r) :
    |g (u (Y r)) i-g (u (Y l)) i| ≤ 2000000*(time η Y r-time η Y l) := by
  apply dominated_increment (x:=fun k => g (u (Y k)) i) (by norm_num) _ l r h
  intro k
  dsimp only
  rw [hy k,dt]
  unfold g u
  rw [full_gate,add_sub_cancel_left]
  exact axis_cap he (Y k) (fun j => ip (x j) (x i)) (fun j => ip_cap j i)

theorem size_cap (he : 0 < η) (S : State) :
    size (u (update L eps η S)-u S) ≤ 3000000*(τ η S)^2 := by
  let V := update L eps η S
  have hh (x y : ℝ) (h : |x-y| ≤ 1000*τ η S) : (x-y)^2 ≤ 1000000*(τ η S)^2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow] at h1
    norm_num at h1
    exact h1
  have h0 : |(u V).1 - (u S).1| ≤ 1000*τ η S := by
    have hg := axis_cap he S (fun _ => 1) (H:=1000) (by intro _; norm_num)
    simp only [mul_one] at hg
    change |(u S).1+η*a S*(∑ i ∈ live L (u S), flow S i)-(u S).1| ≤ _
    rwa [add_sub_cancel_left]
  have h1 : |(u V).2.1 - (u S).2.1| ≤ 1000*τ η S := by
    change |(u S).2.1+η*a S*(∑ i ∈ live L (u S), flow S i * (p i:ℝ))-(u S).2.1| ≤ _
    rw [add_sub_cancel_left]
    apply axis_cap he S
    intro i
    rw [Nat.abs_cast]
    exact_mod_cast (encoded i).1.trans (by decide : L ≤ 1000)
  have h2 : |(u V).2.2 - (u S).2.2| ≤ 1000*τ η S := by
    change |(u S).2.2+η*a S*(∑ i ∈ live L (u S), flow S i * (c i:ℝ))-(u S).2.2| ≤ _
    rw [add_sub_cancel_left]
    apply axis_cap he S
    intro i
    rw [Nat.abs_cast]
    exact_mod_cast (encoded i).2.2.1.trans (by decide : L ≤ 1000)
  change size (u V-u S) ≤ _
  simp only [size,Prod.fst_sub,Prod.snd_sub]
  linarith [hh _ _ h0,hh _ _ h1,hh _ _ h2]

end MAIS.CoinLine.Parity
