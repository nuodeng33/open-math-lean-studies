import PrefixCoreTrace
import PrefixWindow

open MultiplicationBudget
open MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
open MultiplicationBudget.BudgetAsymptotics.Circuit
set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom.Screen

variable {D : Finset ℕ} {s : Node} {a b z k m L h r e : ℕ}

private lemma index_upper {ds : List ℕ} {i : ℕ} (h : Desc ds)
    (le : above a ds ≤ i) : ds.getD i 0 ≤ a := by
  induction ds generalizing i with
  | nil => simp
  | cons x ds ih =>
    rw [above] at le
    cases i with
    | zero =>
      rw [List.getD_cons_zero]
      split at le <;> omega
    | succ i =>
      rw [List.getD_cons_succ]
      apply ih (desc_tail h)
      split at le
      · omega
      next no =>
        cases ds with
        | nil => simp [above]
        | cons y ys =>
          have hy := desc_lt h (show y∈y::ys from List.mem_cons_self)
          rw [above,ite_eq_right (by omega : ¬a < y)]
          exact Nat.zero_le _

private lemma candidate_ok (hs : Describes s D) (ha : a≤r) (hL : L≤r)
    (he : s.loss≤e) (hh : r+e+rank D a+rank D (r-a)≤k^2+2*k+2) :
    candidate s.ds L ((k+1)*(k+1)+1-L-s.loss)=true := by
  let K := (k+1)*(k+1)+1-L-s.loss
  have eq : (k+1)*(k+1)+1=k^2+2*k+2 := by ring
  have sum : rank D a+rank D (r-a)≤K := by unfold K;omega
  have h₁ : s.ds.getD (rank D a) 0 ≤ a := index_upper hs.desc (by rw [hs.above_eq])
  have h₂ : s.ds.getD (K-rank D a) 0 ≤ r-a := index_upper hs.desc (by rw [hs.above_eq];omega)
  have bound : r≤L+K := by unfold K;omega
  unfold candidate
  refine List.any_eq_true.mpr ⟨rank D a,List.mem_range.mpr (by change rank D a < K+1;omega),?_⟩
  exact decide_eq_true (by change s.ds.getD (rank D a) 0 + s.ds.getD (K-rank D a) 0 ≤ L+K;omega)

private lemma allowed_next {x base c K : ℕ} (fee : c≤K)
    (win : x^2 * 2^(L+(base+c)) ≤ L^2 * 2^((m-1)^2+2*(k+1))) :
    c ≤ allowance m L k base x K := by
  have smaller (i : ℕ) (hi : i≤c) : windowOK m L (k+1) (base+i) x=true := by
    rw [windowOK,decide_eq_true_eq]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2) (Nat.add_le_add_left (Nat.add_le_add_left hi base) L))).trans win
  unfold allowance
  split
  · exact fee
  split
  · split
    · exact fee
    next no => exact Nat.le_of_not_gt fun lt => no (smaller 4 lt)
  next no => exact Nat.le_of_not_gt fun lt => no (smaller 3 lt)

structure TrimReady (m L h k : ℕ) (D : Finset ℕ) (e : ℕ) (s : Node) : Prop where
  pivots : Describes s D
  bound : s.loss ≤ e
  pass : trimmed m L h (m-k) s = true

lemma TrimReady.terminal_ready (R : TrimReady (k+1) L h k D e s) (ha : a≤r) (hL : L≤r)
    (hh : r+e+rank D a+rank D (r-a)≤k^2+2*k+2) :
    Ready (k+1) L h k D e s := by
  refine ⟨R.pivots,R.bound,?_⟩
  have ok := R.pass
  rw [show k+1-k = 1 by omega,trimmed] at ok
  rw [Bool.or_eq_true,show k+1-k = 1 by omega,powered]
  right
  simpa only [show ((0:ℕ)==0)=true by decide,candidate_ok R.pivots ha hL R.bound hh,ite_true] using ok

lemma TrimReady.extend (R : TrimReady m L h k D e s) (hk : k+1 < m)
    (hw : Fits m L k e D)
    (hn : Fits m L (k+1) (paid h k e+fee D k a b z) (insert z D))
    (gap : SquareGap D a z)
    (hd : D.card = k+2) (hz : 0 ∈ D) (ok : Choice D a b z) (hr : RepeatBound D a b z)
    (hb : L+paid h k e+fee D k a b z ≤ m*m+1)
    (hg : L ≤ top (insert z D) * 2^(m-(k+1))) :
    ∃ c, TrimReady m L h (k+1) (insert z D) (paid h k e+fee D k a b z) (push s a z c) := by
  have pay : value h k s.loss ≤ paid h k e := by
    unfold value paid
    split
    · exact max_le_max R.bound le_rfl
    exact R.bound
  have head : s.ds.headD 0 ∈ D := by
    apply R.pivots.mem.mp
    cases he : s.ds with
    | nil => have ht := R.pivots.mem.mpr hz;rw [he] at ht;contradiction
    | cons x xs => exact List.mem_cons_self
  have w : windowOK m L k s.loss (s.ds.headD 0) = true := by
    rw [windowOK,decide_eq_true_eq]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.add_le_add_left R.bound L))).trans (hw _ head)
  have B : fee D k a b z ≤ allowance m L k (value h k s.loss) (s.ds.headD 0)
      (m*m+1-L-value h k s.loss) := by
    apply allowed_next (by omega)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
      (Nat.add_le_add_left (Nat.add_le_add_right pay _) L))).trans
      (hn _ (Finset.mem_insert_of_mem head))
  have hphase := R.pass
  rw [show m-k=m-(k+1)+1 by omega,trimmed] at hphase
  dsimp only at hphase
  rw [show m-(m-(k+1)+1)=k by omega,ite_eq_left w,
      ite_eq_right (by simp;omega : ¬(m-(k+1) == 0)=true)] at hphase
  unfold shortPhase at hphase
  dsimp only at hphase
  rw [ite_eq_right (by omega : ¬m*m+1 < L + value h k s.loss)] at hphase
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
  change (if gateOK s a z then trimmed m L h (m-(k+1)) (push s a z (value h k s.loss+c)) else true)=true at hnext
  rw [ite_eq_left (R.pivots.allowed gap)] at hnext
  exact ⟨value h k s.loss+c,R.pivots.push ok.fresh _ _,by dsimp [push];omega,hnext⟩

variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra F K]
variable {V : Space K} {t : Finset K}

theorem trimmed_of_trace (check : checkedWindow m L h=true) (tr : ActualTrace F h k V D e t)
    (hk : k < m) (hb : L+e ≤ m*m+1) (hg : L ≤ top D * 2^(m-k))
    (hw : Fits m L k e D) :
    ∃ s, TrimReady m L h k D e s := by
  induction tr with
  | start => exact ⟨initial,initial_desc,le_rfl,by rw [Nat.sub_zero];exact check⟩
  | @step k e z V D t u f g old hf hg' ok cap gap rec readlow low ih =>
    have le := paid_ge h k e
    have hw0 := hw.back old.record.track ok
    obtain ⟨s,hs⟩ := ih (by omega) (by omega) (old_growth ok (by omega) hg) hw0
    obtain ⟨c,hc⟩ := hs.extend hk hw0 hw gap old.record.track.card old.record.track.fixed.1 ok cap (by omega) hg
    exact ⟨_,hc⟩

end MF25.PrefixFreedom.Screen
