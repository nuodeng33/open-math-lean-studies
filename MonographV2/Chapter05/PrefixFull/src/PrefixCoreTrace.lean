import PrefixCoreFee
import PrefixPowerSplit
import PrefixGrowth

open MultiplicationBudget
open MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
open MultiplicationBudget.BudgetAsymptotics.Circuit
set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom.Screen

variable {D : Finset ℕ} {s : Node} {a b z k m L h r e : ℕ}

structure Ready (m L h k : ℕ) (D : Finset ℕ) (e : ℕ) (s : Node) : Prop where
  pivots : Describes s D
  bound : s.loss ≤ e
  pass : (run m L h (m-k) s || powered m L h (m-k) s) = true

lemma Ready.pay (R : Ready m L h k D e s) : value h k s.loss ≤ paid h k e := by
  unfold value paid
  split
  · exact max_le_max R.bound le_rfl
  exact R.bound

lemma old_growth (ok : Choice D a b z) (hk : k < m)
    (hg : L ≤ top (insert z D) * 2^(m-(k+1))) :
    L ≤ top D * 2^(m-k) := by
  have he : m-k = (m-(k+1))+1 := by omega
  calc
    _ ≤ (2*top D) * 2^(m-(k+1)) := hg.trans (Nat.mul_le_mul_right _ (top_step_le ok))
    _ = _ := by rw [he,pow_succ]; ring

lemma Ready.window (R : Ready m L h k D e s) (hw : Fits m L k e D) (hz : 0 ∈ D) :
    windowOK m L k s.loss (s.ds.headD 0) = true := by
  rw [windowOK,decide_eq_true_eq]
  have head : s.ds.headD 0 ∈ D := by
    apply R.pivots.mem.mp
    cases he : s.ds with
    | nil => have ht := R.pivots.mem.mpr hz;rw [he] at ht;contradiction
    | cons x xs => exact List.mem_cons_self
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.add_le_add_left R.bound L))).trans (hw _ head)

lemma Describes.allowed (hs : Describes s D) (gap : SquareGap D a z) :
    gateOK s a z = true := by
  unfold gateOK
  generalize he : s.ds = xs
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
  | x::y::u::v::w::tail =>
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    intro rejected
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,bne_iff_ne] at rejected
    rcases rejected with ⟨⟨⟨⟨ha,hx⟩,hz⟩,h1⟩,h2⟩
    exact (gap _ (hs.shape he) ha hx hz).elim h1 h2

def attempt (m L h n : ℕ) (s t : Node) :=
  if gateOK s t.one.head t.one.pivot then
    run m L h n t || powered m L h n t
  else true

lemma Ready.step_pass (R : Ready m L h k D e s) (hk : k+1 < m)
    (hw : Fits m L k e D) (hz : 0 ∈ D) :
    phase m L h k s false (attempt m L h (m-(k+1)) s) = true := by
  have test := R.pass
  rw [Bool.or_eq_true] at test
  have nh : (m-(k+1) == 0) = false := by simp;omega
  rcases test with test|test
  · rw [show m-k = m-(k+1)+1 by omega,run,show m-(m-(k+1)+1) = k by omega,nh] at test
    refine power_phase_mono m L h k s _ _ ?_ test
    intro t ht
    unfold attempt
    split
    · rw [ht,Bool.true_or]
    · rfl
  · rw [show m-k = m-(k+1)+1 by omega,powered] at test
    dsimp only at test
    rw [show m-(m-(k+1)+1) = k by omega,ite_eq_left (R.window hw hz),nh,ite_eq_right (by decide : ¬false = true)] at test
    refine power_phase_mono m L h k s _ _ ?_ test
    intro t ht
    unfold attempt
    split
    next good =>
      rw [ite_eq_left good] at ht
      rw [ht,Bool.or_true]
    · rfl

lemma Ready.last_pass (R : Ready (k+1) L h k D e s) (hw : Fits (k+1) L k e D) (hz : 0 ∈ D) :
    lastPhase (k+1) L h k s = true := by
  have test := R.pass
  rw [show k+1-k = 1 by omega,Bool.or_eq_true] at test
  rcases test with test|test
  · rw [run,show k+1-(0+1) = k by omega] at test
    change phase (k+1) L h k s true (run (k+1) L h 0) = true at test
    unfold phase at test
    unfold lastPhase
    dsimp only
    simp only [ite_true] at test
    split
    · rfl
    next hn =>
      rw [ite_eq_right hn] at test
      refine power_walk_mono _ _ _ _ _ _ _ ?_ test
      intro a b z c hit
      simp only [finish,finishTight,tighter,Bool.and_eq_true,Bool.or_eq_true] at hit ⊢
      exact ⟨hit.1.imp_right Or.inl,hit.2⟩
  · rw [powered] at test
    dsimp only at test
    rw [show k+1-(0+1) = k by omega,ite_eq_left (R.window hw hz)] at test
    exact test

lemma Ready.extend (R : Ready m L h k D e s) (hk : k+1 < m)
    (hw : Fits m L k e D) (gap : SquareGap D a z)
    (hd : D.card = k+2) (hz : 0 ∈ D) (ok : Choice D a b z) (hr : RepeatBound D a b z)
    (hb : L+paid h k e+fee D k a b z ≤ m*m+1)
    (hg : L ≤ top (insert z D) * 2^(m-(k+1))) :
    ∃ c, Ready m L h (k+1) (insert z D) (paid h k e+fee D k a b z) (push s a z c) := by
  have pay := R.pay
  have B : fee D k a b z ≤ m*m+1-L-value h k s.loss := by omega
  have hphase := R.step_pass hk hw hz
  unfold phase at hphase
  dsimp only at hphase
  rw [ite_eq_right (by omega : ¬m*m+1 < L + value h k s.loss),ite_eq_right (by decide : ¬false = true)] at hphase
  have positive : 0 < z := Nat.pos_of_ne_zero fun he => ok.fresh (he.symm ▸ hz)
  have lower : (if s.ds.headD 0 * 2^(m-(k+1)) < L then (L-1)/2^(m-(k+1))+1 else 1) ≤ z := by
    split
    next ht =>
      rw [R.pivots.head_eq] at ht
      have hu : top (insert z D) = max z (top D) := by simp [top]
      rw [hu,max_mul] at hg
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^(m-(k+1)))).mpr
      omega
    exact positive
  have upper : z ≤ 2*s.ds.headD 0 := by
    rw [R.pivots.head_eq]
    exact (Finset.le_sup (s:=insert z D) (f:=id) (Finset.mem_insert_self z D)).trans (top_step_le ok)
  obtain ⟨c,hc,hnext⟩ := R.pivots.walk_hit hd ok hr lower upper B hphase
  unfold attempt at hnext
  split at hnext
  · exact ⟨value h k s.loss+c,R.pivots.push ok.fresh _ _,by dsimp [push];omega,hnext⟩
  next bad => exact (bad (R.pivots.allowed gap)).elim

lemma Ready.terminal (R : Ready (k+1) L h k D e s) (hw : Fits (k+1) L k e D) (hd : D.card = k+2) (hz : 0 ∈ D)
    (ok : Choice D a b z) (hr : RepeatBound D a b z)
    (hit : r ∈ insert z D) (hL : L ≤ r) (hzr : z ≤ r)
    (hb : r+paid h k e+fee D k a b z+rank (insert z D) r ≤ (k+1)*(k+1)+1) :
    tighter s k a b z r = true := by
  have pay := R.pay
  have hphase := R.last_pass hw hz
  let K := (k+1)*(k+1)+1-L-value h k s.loss
  have B : fee D k a b z ≤ K := by unfold K;omega
  unfold lastPhase at hphase
  dsimp only at hphase
  rw [ite_eq_right (by omega : ¬(k+1)*(k+1)+1 < L+value h k s.loss)] at hphase
  let lo := if oldAvailable L (L+K) s.ds then 1 else L
  have lower : lo ≤ z := by
    unfold lo
    split
    · exact Nat.pos_of_ne_zero fun he => ok.fresh (he.symm ▸ hz)
    next hn =>
      rcases Finset.mem_insert.mp hit with he|hm
      · exact he ▸ hL
      exact (hn (old_hit R.pivots.desc (R.pivots.mem.mpr hm) hL (by unfold K;omega))).elim
  have upper : z ≤ L+K := by unfold K;omega
  obtain ⟨c,hc,hpass⟩ := R.pivots.walk_hit hd ok hr lower upper B hphase
  change finishTight s k L K a b z c = true at hpass
  unfold finishTight at hpass
  rw [rank_insert ok.fresh,ite_eq_right (not_lt_of_ge hzr),Nat.add_zero] at hb
  have enough : r+above r s.ds ≤ L+K-c := by rw [R.pivots.above_eq];unfold K;omega
  rw [Bool.and_eq_true] at hpass
  rcases hpass with ⟨fresh,old⟩
  rcases Finset.mem_insert.mp hit with he|hm
  · subst r
    simpa [not_lt_of_ge hL,not_lt_of_ge enough] using fresh
  · rw [tighter,Bool.or_eq_true]
    exact Or.inl (past_ok R.pivots.desc (R.pivots.mem.mpr hm) (max_le hL hzr) (by simpa using enough) old)

def Checked (m L h : ℕ) := (excludes m L h || excludesTight m L h) = true

variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
variable {V : Space K} {t : Finset K}

theorem ready_of_trace (check : Checked m L h) (tr : ActualTrace F h k V D e t)
    (hk : k < m) (hb : L+e ≤ m*m+1) (hg : L ≤ top D * 2^(m-k))
    (hw : Fits m L k e D) :
    ∃ s, Ready m L h k D e s := by
  induction tr with
  | start => exact ⟨initial,initial_desc,le_rfl,by rw [Nat.sub_zero];exact check⟩
  | @step k e z V D t u f g old hf hg' ok cap gap rec readlow low ih =>
    have le := paid_ge h k e
    have hw0 := hw.back old.record.track ok
    obtain ⟨s,hs⟩ := ih (by omega) (by omega) (old_growth ok (by omega) hg) hw0
    obtain ⟨c,hc⟩ := hs.extend hk hw0 gap old.record.track.card old.record.track.fixed.1 ok cap (by omega) hg
    exact ⟨_,hc⟩

end MF25.PrefixFreedom.Screen
