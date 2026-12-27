module

public import LogRank.GateRank

/-! Iterate on words of length n over four symbols. A degree-two
rank recurrence holds for arbitrary leaf matrices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k : ℕ}

abbrev Leaf (n : ℕ) := Fin n → Fin 4

def sub {α : Type} (f : Leaf (n+1) → α) (i : Fin 4) : Leaf n → α :=
  fun j => f (Fin.cons i j)

def tree : (n : ℕ) → (Leaf n → Bool) → Bool
  | 0,f => f Fin.elim0
  | n+1,f => gate (tree n (sub f 0)) (tree n (sub f 1))
      (tree n (sub f 2)) (tree n (sub f 3))

theorem tree_true (n : ℕ) : tree n (fun _ => true) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he (i : Fin 4) : tree n (sub (fun _ => true) i) = true := ih
    simp only [tree,he]
    rfl

def network (x : Leaf n → Layer N) : Layer N := fun i j => tree n fun k => x k i j

theorem network_succ (x : Leaf (n+1) → Layer N) :
    network x = liftGate (network (sub x 0)) (network (sub x 1))
      (network (sub x 2)) (network (sub x 3)) := by
  funext i j
  rw [network,tree]
  rfl

theorem network_rank (hq : 0 < q) (x : Leaf n → Layer N)
    (h : ∀ k, (bitMatrix (x k)).rank ≤ q) :
    7*(bitMatrix (network x)).rank ≤ (7*q)^(2^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_one]
    exact Nat.mul_le_mul_left _ (h Fin.elim0)
  | succ n ih =>
    let g := (7*q)^(2^n)
    let u := g/7
    have hu : 0 < u := by
      have hx : 7 ≤ g := (show 7 ≤ 7*q by omega).trans
        (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
      unfold u
      omega
    have hp (i : Fin 4) : (bitMatrix (network (sub x i))).rank ≤ u := by
      have he := ih (sub x i) (fun j => h _)
      unfold u g
      omega
    rw [network_succ,pow_succ _ n,pow_mul]
    apply (Nat.mul_le_mul_left 7 (liftGate_rank hu (hp 0) (hp 1) (hp 2) (hp 3))).trans
    rw [show 7*(7*u^2)=(7*u)^2 by ring]
    exact Nat.pow_le_pow_left (show 7*u ≤ g by unfold u; omega) 2

theorem network_diag (x : Leaf n → Layer N) (h : ∀ k i, x k i i = true) (i : Fin N) :
    network x i i = true := by
  simp only [network,h,tree_true]

def split (α : Type) : (Leaf (n+1) → α) ≃ (Fin 4 → Leaf n → α) :=
  let e : Fin 4 × Leaf n ≃ Leaf (n+1) := Fin.consEquiv (fun _ => Fin 4)
  (e.symm.arrowCongr (Equiv.refl α)).trans (Equiv.curry _ _ _)

theorem split_app {α : Type} (f : Leaf (n+1) → α) (i : Fin 4) : split α f i = sub f i := rfl

end LogRank.FourTree
