module

public import LogRank.LogClique

/-! Intersections of graphs on the same labels. Their rank is at
most the product of the layer ranks by diagonal restriction of
the Cartesian tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

variable {q d a p : ℕ}

def conjunction (g : Fin t → Layer N) : Layer N :=
  fun x y => decide (∀ i, g i x y = true)

theorem meet_rank (g h : Layer N) :
    (bitMatrix fun x y => g x y && h x y).rank ≤ (bitMatrix g).rank * (bitMatrix h).rank := by
  rw [← Dilute.rank_table]
  exact rank_pullInputs (Dilute.table g h) (fun x => (x,x)) (fun y => (y,y))

theorem conjunction_rank (g : Fin t → Layer N) (hr : ∀ i, (bitMatrix (g i)).rank ≤ R) :
    (bitMatrix (conjunction g)).rank ≤ R^t := by
  induction t with
  | zero =>
    rw [pow_zero]
    have h (x y : Fin N) : conjunction g x y = true := by simp [conjunction]
    exact bit_block_rank (f := conjunction g) id id h
  | succ t ih =>
    let u (i : Fin t) := g i.succ
    have he : conjunction g = fun x y => g 0 x y && conjunction u x y := by
      funext x y
      simp [conjunction,u,Fin.forall_fin_succ]
    rw [he,pow_succ']
    exact (meet_rank (g 0) (conjunction u)).trans (Nat.mul_le_mul (hr 0)
      (ih u (fun i => hr i.succ)))

theorem conjunction_symm (g : Fin t → Layer N) (hs : ∀ i, Function.swap (g i) = g i) :
    Function.swap (conjunction g) = conjunction g := by
  funext x y
  have he (i : Fin t) : g i y x = g i x y := congrFun (congrFun (hs i) x) y
  simp only [Function.swap,conjunction,he]

theorem conjunction_diag (g : Fin t → Layer N) (hd : ∀ i j, g i j j = true) (x : Fin N) :
    conjunction g x x = true :=
  decide_eq_true fun i => hd i x

theorem common_iff (g : Fin t → Layer N) : Common g s ↔ Clique (conjunction g) s := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,fun i j => decide_eq_true (fun k => ha k i j)⟩
  rintro ⟨a,ha⟩
  exact ⟨a,fun i j k => of_decide_eq_true (ha j k) i⟩

end LogRank.Grid
