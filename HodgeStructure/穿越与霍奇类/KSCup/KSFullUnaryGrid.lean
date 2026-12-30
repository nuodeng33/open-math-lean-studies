import KSFullUnaryClosed

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
open KSDeck (Γ Sec Data V)
open KSKoszul

def word {p : ℕ} (w : KSPlane.Cell p) : Word :=
  fun i => if h : i≤p then w.val ⟨i,Nat.lt_succ_of_le h⟩ else 0

theorem wordAt {p : ℕ} (w : KSPlane.Cell p) (i : ℕ) (h : i≤p) :
    word w i = w.val ⟨i,Nat.lt_succ_of_le h⟩ := by rw [word,dite_eq_left h]

theorem wordZero {p : ℕ} (w : KSPlane.Cell p) : word w 0 = 0 :=
  (wordAt _ _ (Nat.zero_le _)).trans w.property

theorem wordErase {p : ℕ} (w : KSPlane.Cell (p+1)) (i : ℕ) (j : ℕ) (h : j ≤ p) :
    addAll (KSPlane.tag w i) (word (KSPlane.erase w i)) j =
      omitAt i (word w) j := by
  have a : (if j < i then j else j+1) ≤ p+1 := by split <;> omega
  rw [addAll,wordAt _ _ h,omitAt,wordAt _ _ a]
  exact sub_add_cancel _ _

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

abbrev Coef (A : Type) [AddCommGroup A] [Module ℂ A] := Γ → Sec A

def transport (U : Data A) : Action (Coef A) where
  move a := {
    toFun := fun X m => U.move a.2 (X (m+a.1))
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _ }
  identity := by
    intro X
    funext m
    change U.move 0 (X (m+0)) = _
    rw [U.moveZero,add_zero]
  together := by
    intro a b X
    funext m
    change U.move a.2 (U.move b.2 (X (m+a.1+b.1))) =
      U.move (a.2+b.2) (X (m+(a.1+b.1)))
    rw [U.successive,add_assoc]

theorem shifted (U : Data A) (n : ℕ) (H : Word → Coef A)
    (d : order n H) (e : (transport U).equivariant H)
    (w : Γ × KSPlane.Cell (n+1)) (i : ℕ) :
    U.move (KSPlane.jump w i) (H (word (KSPlane.reindex w i).2) (KSPlane.reindex w i).1) =
      H (omitAt i (word w.2)) w.1 := by
  have p := d _ _ (wordErase w.2 i)
  rw [e] at p
  exact congrFun p _

end
end KSUnary