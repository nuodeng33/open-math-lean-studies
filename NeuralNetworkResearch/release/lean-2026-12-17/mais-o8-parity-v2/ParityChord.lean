import ParityJet
/-! The essential replacement for orthogonal projections: if every active
    mask recurs near both endpoints, the projected *chord* can be tested
    against every velocity along the whole interval. Telescoping gives
    its squared length, bounded below via the label separator. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter
open scoped Topology

theorem chain_le {f g : ℕ → ℝ} {l r : ℕ} (hl : l ≤ r)
    (h : ∀ n, l ≤ n → n < r → f (n+1)-f n ≤ g (n+1)-g n) :
    f r-f l ≤ g r-g l := by
  induction r,hl using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    linarith [h k hk (Nat.lt_succ_self k),
      ih (fun j hj hj' => h j hj (hj'.trans_le (Nat.le_succ k)))]

variable {η s : ℝ} {Y : ℕ → State} {l r : ℕ}
def Solid (s : ℝ) (Y : ℕ → State) (l r : ℕ) :=
  ∀ n, l ≤ n → n < r → Flight (Y n) ∧ a (Y n) = s*|a (Y n)|

theorem advance (he : 0 < η) (hy : motion η Y) (hs : s=1 ∨ s= -1)
    (hl : l ≤ r) (h : Solid s Y l r) :
    runway*(clock η Y r-clock η Y l) ≤ s*(sep (u (Y r))-sep (u (Y l))) := by
  rw [mul_sub,mul_sub]
  apply chain_le (f:=fun n => runway * clock η Y n) (g:=fun n => s * sep (u (Y n))) hl
  intro n hn hn'
  have hh := (h n hn hn').2
  have hk := mul_le_mul_of_nonneg_left (h n hn hn').1.1
    (show 0 ≤ η*|a (Y n)| by positivity)
  rw [←mul_sub,tick,hy n,sep_step]
  have h0 : η*a (Y n)*diss (Y n) = η*(s*|a (Y n)|)*diss (Y n) := by rw [←hh]
  rw [h0]
  rcases hs with h1|h1 <;> rw [h1] <;> linarith

def maskAt (Y : ℕ → State) (n : ℕ) := live L (u (Y n))

theorem chord (he : 0 < η) (hy : motion η Y) (hs : s=1 ∨ s= -1)
    (hl : l ≤ r) (h : Solid s Y l r)
    (hr : Drift.Rich margin (clock η Y) (maskAt Y) l r) :
    let T := clock η Y r-clock η Y l
    let D := u (Y r)-u (Y l)
    dot D (u (Y r)) - dot D (u (Y l)) ≤
      T * (s * (grad0 (Y r) - grad0 (Y l)) + 4000000*margin*T) := by
  intro T D
  let P := s * (grad0 (Y r) - grad0 (Y l)) + 4000000*margin*T
  have ht : 0 ≤ T := sub_nonneg.mpr (clock_mono he Y hl)
  change _ ≤ (clock η Y r-clock η Y l)*P
  rw [sub_mul]
  apply chain_le (f:=fun n => dot D (u (Y n))) (g:= fun n => clock η Y n*P) hl
  intro n hn hn'
  obtain ⟨⟨i,hi,_,hei,hci⟩,⟨j,_,hj,hej,hcj⟩⟩ := hr n hn hn'
  have hi' : Edge (Y n) (Y l) T := by
    apply edge (V:=Y i) hei
    intro d
    rw [abs_sub_comm]
    exact (travel he hy d hi).trans (mul_le_mul_of_nonneg_left hci (by norm_num))
  have hj' : Edge (Y n) (Y r) T := by
    apply edge (V:=Y j) hej
    intro d
    exact (travel he hy d hj.le).trans (mul_le_mul_of_nonneg_left hcj (by norm_num))
  have hc := abs_le.mp (jet_est ht (h n hn hn').1 hi' hj' (fun i => travel he hy i hl))
  have hp : s * (∑ i : Site, jet (Y n) D i) ≤ P := by
    unfold P D
    rcases hs with h1|h1 <;> rw [h1] <;> linarith
  rw [←sub_mul,tick,hy n,jet_step]
  have h0 : η*a (Y n) = η*|a (Y n)| * s := by rw [mul_assoc,mul_comm |a (Y n)| s,←(h n hn hn').2]
  rw [h0,mul_assoc]
  exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem chord_gain (he : 0 < η) (hy : motion η Y) (hs : s=1 ∨ s= -1)
    (hl : l ≤ r) (h : Solid s Y l r)
    (hr : Drift.Rich margin (clock η Y) (maskAt Y) l r) :
    runway^2/4 * (clock η Y r-clock η Y l) ≤ s*grad0 (Y r)-s*grad0 (Y l) := by
  let T := clock η Y r-clock η Y l
  have ht : 0 ≤ T := sub_nonneg.mpr (clock_mono he Y hl)
  have h1 := advance he hy hs hl h
  have h2 := chord he hy hs hl h hr
  let U := u (Y r)
  let V := u (Y l)
  change runway*T ≤ s*(sep U-sep V) at h1
  have h3 := pow_le_pow_left₀ (mul_nonneg runway_pos.le ht) h1 2
  rw [mul_pow s,show s^2 = 1 by rcases hs with h|h <;> norm_num [h]] at h3
  have h4 : (sep U - sep V)^2 ≤ 2*(dot (U-V) U - dot (U-V) V) := by
    simp only [sep,dot,Prod.fst_sub,Prod.snd_sub]
    linarith [sq_nonneg (U.1-V.1),sq_nonneg (U.2.1-V.2.1+(U.2.2-V.2.2))]
  change dot (U-V) U-dot (U-V) V ≤ T*(s*(grad0 (Y r)-grad0 (Y l))+4000000*margin*T) at h2
  change runway^2/4*T ≤ _
  rcases ht.eq_or_lt with h0|h0
  · rw [← h0,mul_zero,← mul_sub]
    have h5 := base_travel he hy hl
    change _ ≤ 1000000*T at h5
    rw [←h0,mul_zero] at h5
    rw [abs_nonpos_iff.mp h5,mul_zero]
  · apply le_of_mul_le_mul_left _ h0
    unfold margin at h2
    linarith [sq_nonneg (runway*T)]

end MAIS.CoinLine.Parity
