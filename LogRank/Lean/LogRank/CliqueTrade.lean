module

public import LogRank.GridAreaCost

/-! A tradeoff between clique size and the cost of finishing the
protocol. The cost is linear in the binary logarithm of the order
plus a square-root term, before recursion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {j d : ℕ}

def CliqueAt (R D n : ℕ) : Prop :=
  ∀ g : Fin (2^n) → Fin (2^n) → Bool,
    Function.swap g = g → (∀ i, g i i = true) → (bitMatrix g).rank ≤ (R+1)^2 →
      Clique g (side D (n+1))

theorem CliqueAt.mono (e : CliqueAt R D n) (hd : d ≤ D) : CliqueAt R d n := by
  intro g hs ht hg
  obtain ⟨l,hl⟩ := e g hs ht hg
  have h : side d (n+1) ≤ side D (n+1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
  exact ⟨(Fin.castLEEmb h).trans l,fun i j => hl _ _⟩

theorem CliqueAt.square (h : CliqueAt R D n) : SquareAt R D (n+1) := by
  intro f hf
  obtain ⟨b,l,hl⟩ := diagonal_list f
  let U := Fin (2^(n+1))
  let u (i j : U) := decide (f i j = b)
  let a (i) := (l i,l i)
  let g (i j) := Dilute.mirror u (a i) (a j)
  have he (i j) : g i j = (u (l i) (l j) && u (l j) (l i)) := rfl
  have hs : Function.swap g = g := by
    funext i j
    rw [Function.swap,he,he,Bool.and_comm]
  have hd i : g i i = true := by simp [he,u,hl]
  have hr : (bitMatrix g).rank ≤ (R+1)^2 := by
    apply (rank_pullInputs (Dilute.mirror u) a a).trans
    rw [Dilute.rank_mirror]
    apply Nat.pow_le_pow_left
    have hu : bitMatrix u = colorMatrix f b := by ext; simp [u]
    rw [hu]
    exact (color_rank_le f b).trans (Nat.add_le_add_right hf 1)
  obtain ⟨j,hj⟩ := h g hs hd hr
  refine ⟨b,j.trans l,j.trans l,fun x y => ?_⟩
  have hm := hj x y
  rw [he,Bool.and_eq_true] at hm
  exact of_decide_eq_true hm.1

theorem CliqueAt.protocol (e : CliqueAt R D n) (hd : 0 < D)
    (hj : R+1 ≤ D*4^j) :
    AllBelow R (depth R (16*(n+1)+SparsePhase.areaCost j)) :=
  e.square.protocol hd (by omega) hj

theorem GraphAt.direct (e : GraphAt R n) (hR : 0 < R) :
    AllBelow R (depth R (16*(n+1))) :=
  SquareAt.direct_protocol (R := R) (D := 2*R) (n := n+1)
    e.atSize (by omega) (by omega) (by omega)

def divisor (R j : ℕ) := R/4^j+1

theorem divisor_cost (R j : ℕ) : R+1 ≤ divisor R j * 4^j := by
  have ht := Nat.mod_lt R (show 0 < 4^j by positivity)
  have hp := Nat.mod_add_div R (4^j)
  rw [divisor,Nat.add_mul,Nat.one_mul,Nat.mul_comm (R/4^j)]
  omega

theorem divisor_le (hR : 0 < R) (j : ℕ) : divisor R j ≤ 2*R := by
  have := Nat.div_le_self R (4^j)
  unfold divisor
  omega

theorem CliqueAt.finish (e : CliqueAt R (divisor R j) n) :
    AllBelow R (depth R (16*(n+1)+SparsePhase.areaCost j)) :=
  e.protocol (Nat.succ_pos _) (divisor_cost _ _)

end LogRank.Grid
