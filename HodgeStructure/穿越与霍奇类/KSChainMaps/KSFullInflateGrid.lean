import KSFullImplementMiddle

namespace KSInflate
open KSUnary KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift grid Cell tag reindex jump nerve)
open KSDeck (Γ V Sec)
open KSSingle (coords)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U) (m : Γ) (z : V)

def cell (p : ℕ) (s : Word) : Cell p :=
  ⟨fun i => s i - s 0,sub_self _⟩

def place (p : ℕ) (s : Word) := (m + (s 0).1,cell p s)

theorem inWord (p : ℕ) (s : Word) (i : ℕ) (h : i≤p) :
    addAll (s 0) (word (cell p s)) i = s i := by
  rw [addAll,wordAt _ _ h]
  exact sub_add_cancel _ _

theorem tagAt (p : ℕ) (s : Word) (i : ℕ) :
    tag (cell (p+1) s) i = omitAt i s 0 - s 0 := rfl

theorem shift (p : ℕ) (s : Word) (i : ℕ) :
    reindex (place m (p+1) s) i = place m p (omitAt i s) := by
  apply Prod.ext
  · change m + (s 0).1 + (tag (cell (p+1) s) i).1 = _
    rw [tagAt]
    change m + (s 0).1 + ((omitAt i s 0).1 - (s 0).1) = m + (omitAt i s 0).1
    abel
  apply Subtype.ext
  funext k
  change (omitAt i s k - s 0) - tag (cell (p+1) s) i = omitAt i s k - omitAt i s 0
  rw [tagAt,sub_sub_sub_cancel_right]

theorem moved (p : ℕ) (s : Word) (i : ℕ) :
    (s 0).2 + jump (place m (p+1) s) i = (omitAt i s 0).2 := by
  change (s 0).2 + (tag (cell (p+1) s) i).2 = _
  rw [tagAt]
  exact add_sub_cancel _ _

theorem fixed (p : ℕ) : order p (cell p) := by
  intro s t h
  apply Subtype.ext
  funext i
  change s i - s 0 = t i - t 0
  rw [h _ (Nat.le_of_lt_succ i.isLt),h _ (Nat.zero_le _)]

end
end KSInflate