import OddLabels

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ}

def layer : ℕ → Co (Mark n)
  | 0 => fun l => decide (l = [])
  | k+1 => fun l => pick l && delta (layer k) l

theorem symLayer (k : ℕ) : SymmetricCo (layer (n:=n) k) := by
  induction k with
  | zero =>
    intro l r h
    have e : l = [] ↔ r = [] := by
      rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,h.length_eq]
    simp only [layer,e]
  | succ k h =>
    intro l r hp
    simp only [layer,pick_sym _ _ hp,symDelta h _ _ hp]

theorem redLayer (k : ℕ) : Reduced (layer (n:=n) k) := by
  induction k with
  | zero =>
    intro l h
    have hh : l ≠ [] := by rintro rfl; exact h (by simp)
    simp [layer,hh]
  | succ k h =>
    intro l hl
    simp only [layer,redDelta (symLayer _) h _ hl,Bool.and_false]

theorem degLayer (k : ℕ) : Degree k (layer (n:=n) k) := by
  induction k with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ k h =>
    intro l hl
    simp only [layer,degreeNext h _ hl,Bool.and_false]

theorem ceiling {l : List (Mark n)} (h : Fit l) :
    delta (layer n) l = false := by
  by_cases hn : l.Nodup
  · exact degreeNext (degLayer _) _ (Nat.lt_succ_of_le (fit_length h hn))
  · exact redDelta (symLayer _) (redLayer _) l hn

theorem sumOpposite {k : ℕ} {l : List (Mark n)} (hf : Fit l)
    (h : delta (turn swap (layer k)) l = false) :
    turn swap (layer (k+1)) l = delta (layer k) l := by
  by_cases e : l = []
  · subst l
    simp [turn,pull,mix,layer,delta]
  rw [commute] at h
  unfold turn mix pull at *
  simp only [layer,opposite_pick hf e]
  exact (show ∀ s a b : Bool, (a ^^ b) = false →
    ((s && a) ^^ ((!s) && b)) = a by decide) _ _ _ h

theorem step (k : ℕ) {l : List (Mark n)} (hf : Fit l) :
    turn swap (layer (k+1)) l = delta (layer k) l := by
  induction k generalizing l with
  | zero =>
    apply sumOpposite hf
    apply delta_zero
    intro s
    simp [layer,turn,mix,pull]
  | succ k ih =>
    apply sumOpposite hf
    refine (dLocal (g:=delta (layer k)) (fun s hs => ih (fit_mono hf hs))).trans ?_
    exact twice _ _

end OddCube
