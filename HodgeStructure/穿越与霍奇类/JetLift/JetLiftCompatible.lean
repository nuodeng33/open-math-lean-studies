import JetLiftDiagram

namespace JetLift

variable {I K H J : Type*} [AddCommGroup I] [AddCommGroup K]
    [AddCommGroup H] [AddCommGroup J] {N r : ℕ} (T : Diagram I K H J N r)

theorem split_unique (V : Vanish T) (s : H →+ K)
    (h : ∀ x, s (N^r • T.ch x) = step T.b r x) : s = split T V := by
  ext y
  have e := h (pick T V y)
  rw [pick_spec,T.rightInv] at e
  exact e

theorem split_injective (V : Vanish T) : Function.Injective (split T V) :=
  fun x y h => (integral_section T V x).symm.trans
    ((congrArg T.ch h).trans (integral_section T V y))

theorem avoids_piece (V : Vanish T) (hr : 0 < r) {G : Type*} [AddCommGroup G]
    (f : K →+ G) (kill : ∀ x, f (T.b x) = 0) (y : H) :
    f (split T V y) = 0 := by
  cases r with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hr)
  | succ k => exact kill _

theorem sign (V : Vanish T) (hr : 0 < r)
    (g : K →+ K) (swap : ∀ x, g (T.b x) = -T.b x) (y : H) :
    g (split T V y) = - split T V y := by
  cases r with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hr)
  | succ k => exact swap _

variable {I' K' H' J' : Type*} [AddCommGroup I'] [AddCommGroup K']
    [AddCommGroup H'] [AddCommGroup J'] (U : Diagram I' K' H' J' N r)

theorem split_natural (V : Vanish T) (W : Vanish U)
    (f : K →+ K') (g : H →+ H')
    (trans : ∀ x, f (T.b x) = U.b (f x))
    (square : ∀ x, U.ch (f x) = g (T.ch x)) (y : H) :
    f (split T V y) = split U W (g y) := by
  change f (step T.b r (pick T V y)) = _
  rw [step_natural _ _ f trans]
  symm
  apply by_any
  rw [square,pick_spec]
  calc
    _ = U.divide (N^r • g (T.divide y)) := (U.leftInv _).symm
    _ = _ := by rw [← map_nsmul,T.rightInv]

variable {B C D A F G : ℕ → Type*} [∀ i, AddCommGroup (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, AddCommGroup (D i)]
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (F i)] [∀ i, AddCommGroup (G i)]

theorem from_cuts (L : Strata B C D) (R : Strata A F G) (k : ℕ)
    (M : Diagram (B k) K H (A k) N (k+1))
    (hl : M.a = L.op k) (hr : M.d = R.op k) : Vanish M := by
  constructor
  · rw [hl]
    exact all_killed L k
  · rw [hr]
    exact all_killed R k

theorem canonical_from_cuts (L : Strata B C D) (R : Strata A F G) (k : ℕ)
    (M : Diagram (B k) K H (A k) N (k+1))
    (hl : M.a = L.op k) (hr : M.d = R.op k) :
    ∃! s : H →+ K, (∀ y, M.ch (s y) = y) ∧
      (∀ x, s (N^(k+1) • M.ch x) = step M.b (k+1) x) := by
  have V := from_cuts L R k M hl hr
  exact ⟨split M V,⟨integral_section M V,at_multiple M V⟩,
    fun g hg => split_unique M V g hg.2⟩

end JetLift
