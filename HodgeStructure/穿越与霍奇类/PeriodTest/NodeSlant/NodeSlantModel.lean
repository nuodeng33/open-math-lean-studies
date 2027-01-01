import NodeSlantVanish
import NodeSlantTrace
import NodeSlantDegree

namespace NodeSlant
noncomputable section

open Function

variable {g r : ℕ}

def test (x : Tensor g r) (is : List (Fin g × Fin g)) : Tensor g r :=
  is.foldl (fun y p => raiseSym y p.1 p.2) x

def Silent (x : Tensor g r) (k : ℕ) : Prop :=
  ∀ is : List (Fin g × Fin g), is.length ≤ k → ∀ w, height w = 0 → test x is w = 0

theorem at_zero (x : Tensor g r) {k : ℕ} (h : Silent x k) (w : Word g r)
    (hw : height w = 0) : x w = 0 := h [] (Nat.zero_le _) w hw

theorem silent_raise (x : Tensor g r) {k : ℕ} (h : Silent x (k+1)) (i j : Fin g) :
    Silent (raiseSym x i j) k := by
  intro is hi w hw
  exact h ((i,j) :: is) (by simpa only [List.length_cons] using Nat.succ_le_succ hi) w hw

theorem separate_cap [NeZero g] (k : ℕ) (x : Tensor g r) (hx : Harmonic x)
    (hc : Capped x k) (h : Silent x k) : x = 0 := by
  induction k generalizing x with
  | zero =>
    funext w
    by_cases hw : height w = 0
    · exact at_zero x h w hw
    · exact hc w (Nat.pos_of_ne_zero hw)
  | succ k ih =>
    have hR (i j : Fin g) : raiseSym x i j = 0 :=
      ih _ (harmonic_raise x hx i j) (cap_raise x hc i j) (silent_raise x h i j)
    funext w
    by_cases hw : ∃ a i, w a = f i
    · obtain ⟨a,i,ha⟩ := hw
      exact vanish_at_f x hx hR w a i ha
    · apply at_zero x h w
      refine Finset.sum_eq_zero fun a _ => ?_
      split
      · rename_i ha
        exact (hw ⟨a,(w a).2, Prod.ext ha rfl⟩).elim
      · rfl

theorem separate [NeZero g] (x : Tensor g r) (hx : Harmonic x) (h : Silent x r) :
    x = 0 :=
  separate_cap r x hx (fun w hw => (not_lt.mpr (height_le w) hw).elim) h

end
end NodeSlant
