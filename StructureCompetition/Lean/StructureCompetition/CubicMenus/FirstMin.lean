module

public import StructureCompetition.CubicMenus.Bisection
public import StructureCompetition.CubicMenus.Slope

@[expose] public section

namespace StructureCompetition.CubicMenus

variable {f : ℕ → ℝ} {l h i j m : ℕ} {b t w : ℝ} {p : ℕ}

/-- One-sided convexity of discrete differences suffices. -/
def FallingConvex (f : ℕ → ℝ) (l h : ℕ) : Prop :=
  ∀ i j, l ≤ i → i ≤ j → j < h → f (j+1) ≤ f j →
    f (i+1)-f i ≤ f (j+1)-f j

/-- The minimizer is the first index where the forward difference is
nonnegative, or the last index if no such step occurs. -/
structure FirstMinimum (f : ℕ → ℝ) (l h m : ℕ) : Prop where
  left : l ≤ m
  right : m ≤ h
  before : ∀ i, l ≤ i → i < m → f (i+1) < f i
  after : ∀ i, m ≤ i → i < h → f i ≤ f (i+1)

lemma FirstMinimum.antitone (hm : FirstMinimum f l h m) (hi : l ≤ i) (hij : i ≤ j)
    (hj : j ≤ m) : f j ≤ f i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (hm.before k (hi.trans hk) hj).le.trans (ih (by omega))

lemma FirstMinimum.monotone (hm : FirstMinimum f l h m) (hi : m ≤ i) (hij : i ≤ j)
    (hj : j ≤ h) : f i ≤ f j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    exact (ih (by omega)).trans (hm.after k (hi.trans hk) hj)

theorem FirstMinimum.le (hm : FirstMinimum f l h m) (hi : l ≤ i) (hi' : i ≤ h) :
    f m ≤ f i := by
  rcases le_total i m with hl|hr
  · exact hm.antitone hi hl le_rfl
  · exact hm.monotone le_rfl hr hi'

theorem FirstMinimum.strict_before (hm : FirstMinimum f l h m) (hi : l ≤ i) (hi' : i < m) :
    f m < f i :=
  (hm.antitone (Nat.le_succ_of_le hi) hi' le_rfl).trans_lt (hm.before i hi hi')

/-- A pure comparison routine. In the reflected interval the upper
midpoint is the lower midpoint of the original interval. -/
def firstMinBy (cmp : ℕ → Bool) (l h : ℕ) : ℕ × ℕ :=
  let result := lastTrue (fun j => decide (j = l) || cmp (l+h-j)) l h
  (l+h-result.1,result.2)

theorem firstMinBy_correct {cmp : ℕ → Bool} (hl : l ≤ h)
    (hc : FallingConvex f l h)
    (he : ∀ i, l ≤ i → i < h → (cmp i = true ↔ f i ≤ f (i+1))) :
    let r := firstMinBy cmp l h
    FirstMinimum f l h r.1 ∧ r.2 ≤ Nat.clog 2 (h-l+1) := by
  let test := fun j => decide (j = l) || cmp (l+h-j)
  have htest (i : ℕ) (hi : l < i) (hi' : i ≤ h) :
      test i = true ↔ f (l+h-i) ≤ f (l+h-i+1) := by
    simp only [test,Bool.or_eq_true,decide_eq_true_eq,hi.ne',false_or]
    exact he _ (by omega) (by omega)
  have h0 : test l = true := by simp [test]
  have hanti : ∀ i j, l ≤ i → i ≤ j → j ≤ h → test j = true → test i = true := by
    intro i j hi hij hj htestj
    rcases hi.eq_or_lt with hEq|hLt
    · rwa [← hEq]
    rw [htest i hLt (hij.trans hj)]
    have hf := (htest j (hLt.trans_le hij) hj).mp htestj
    by_contra! hn
    have := hc (l+h-j) (l+h-i) (by omega) (by omega) (by omega) hn.le
    linarith
  let r := lastTrue test l h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := lastTrue_correct hl h0 hanti
  change l ≤ r.1 at h₁
  change r.1 ≤ h at h₂
  change test r.1 = true at h₃
  change ∀ i, l ≤ i → i ≤ h → test i = true → i ≤ r.1 at h₄
  change FirstMinimum f l h (l+h-r.1) ∧ _
  refine ⟨⟨by omega,by omega,?_,?_⟩,h₅⟩
  · intro i hi hi'
    by_contra! hn
    have hle := h₄ (l+h-i) (by omega) (by omega)
      ((htest _ (by omega) (by omega)).mpr (by rwa [show l+h-(l+h-i) = i by omega]))
    omega
  · intro i hi hi'
    have hyes := hanti (l+h-i) r.1 (by omega) (by omega) h₂ h₃
    rw [htest _ (by omega) (by omega),show l+h-(l+h-i) = i by omega] at hyes
    exact hyes

noncomputable def firstMin (f : ℕ → ℝ) (l h : ℕ) : ℕ :=
  (firstMinBy (fun i => decide (f i ≤ f (i+1))) l h).1

theorem firstMin_correct (hl : l ≤ h) (hc : FallingConvex f l h) :
    FirstMinimum f l h (firstMin f l h) :=
  (firstMinBy_correct (cmp := fun i => decide (f i ≤ f (i+1)))
    hl hc (by intros; simp)).1

theorem signCost_falling (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w) (p h : ℕ) :
    FallingConvex (signCost b t w p) 1 h :=
  fun _ _ hi hij _ hj => signCost_diff ht hb hw hi hij hj

theorem sign_firstMin (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w) (p : ℕ) (hh : 1 ≤ h) :
    FirstMinimum (signCost b t w p) 1 h (firstMin (signCost b t w p) 1 h) :=
  firstMin_correct hh (signCost_falling ht hb hw _ _)

/-- Only the two clamped neighbors of the continuous optimum can
be the first integer minimizer. The endpoint cases include p=0. -/
theorem sign_min_bracket (ht : 1 ≤ t) (hb : 0 < b) (hw : 0 < w)
    (hm : FirstMinimum (signCost b t w p) 1 h m) :
    (1 < m → (m:ℝ)-1 < turning b t w p) ∧ (m < h → turning b t w p < (m:ℝ)+1) := by
  constructor
  · intro h1
    obtain ⟨x,hx,he⟩ := signCost_step ht hb hw p (i := m-1) (by omega)
    have hs := hm.before (m-1) (by omega) (by omega)
    have hx' : 0 < x := lt_trans (Nat.cast_pos.mpr (by omega) : (0:ℝ) < ((m-1:ℕ):ℝ)) hx.1
    have hneg := (slope_neg_iff ht hb hw p hx').mp (he.trans_lt (sub_neg.mpr hs))
    rw [Nat.cast_sub hm.left,Nat.cast_one] at hx
    exact hx.1.trans hneg
  · intro h2
    obtain ⟨x,hx,he⟩ := signCost_step ht hb hw p hm.left
    have hmp := hm.left
    have hx' : 0 < x := lt_trans (by positivity : (0:ℝ) < m) hx.1
    have hs := (sub_nonneg.mpr (hm.after m le_rfl h2)).trans_eq he.symm
    exact lt_of_le_of_lt (le_of_not_gt fun hn =>
      hs.not_gt ((slope_neg_iff ht hb hw p hx').mpr hn)) hx.2

end StructureCompetition.CubicMenus
