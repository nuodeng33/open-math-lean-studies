module

public import LogRank.RelayCostTable
public import LogRank.QueryGraft
public import LogRank.RowCodesReduced

/-! Compute the address bits in order, then send the indicated letter and the answer. -/

@[expose] public section
set_option autoImplicit false

namespace LogRank.RelayCost

open LogRankConjecture
variable {X Y : Type} {s d m n : ℕ}

/-- Each of the selectors can run on the original inputs. -/
theorem select (a : Fin s → X → Y → Bool) (ha : ∀ i, Computes (a i) m)
    (g : (Fin s → Bool) → X → Y → Bool) (hg : ∀ t, Computes (g t) n) :
    Computes (fun x y => g (fun i => a i x y) x y) (s*m+n) := by
  induction s with
  | zero =>
    rw [Nat.zero_mul,zero_add]
    convert hg Fin.elim0 using 1
    funext x y
    rw [Subsingleton.elim (fun i => a i x y) (Fin.elim0 : Fin 0 → Bool)]
  | succ s ih =>
    rw [Nat.succ_mul,show s*m+m+n = m+(s*m+n) by omega]
    let b (i : Fin s) := a i.succ
    have h (p : Bool) := ih b (fun i => ha i.succ) (fun t => g (Fin.cons p t))
      (fun t => hg _)
    have hh := Queries.compose (ha 0)
      (g := fun p x y => g (Fin.cons p (fun i => b i x y)) x y) h
    convert hh using 1
    funext x y
    exact congrArg (fun t => g t x y) (Fin.cons_self_tail (fun i => a i x y)).symm

theorem computes {f : X → Y → Bool} (hf : Computes f m) (s d : ℕ)
    (z : (Fin s → Bool) ≃ Fin (2^s)) :
    Computes (table f s d z) (s*m+d+1) := by
  rw [Nat.add_assoc]
  let a (i : Fin s) (x : Input X s d) (y : Input Y s d) := f (x.1 i) (y.1 i)
  let g (t : Fin s → Bool) (x : Input X s d) (y : Input Y s d) :=
    SlotTable.parity d (x.2 (z t)) (y.2 (z t))
  refine select a (fun i => hf.pullInputs (fun x : Input X s d => x.1 i)
    (fun y : Input Y s d => y.1 i)) g ?_
  have hc : Fintype.card (Paths.Bits d) ≤ 2^d := by
    simp [Paths.Bits,Paths.Word]
  exact fun t => (computes_direct hc (SlotTable.parity d)).pullInputs
    (fun x : Input X s d => x.2 (z t)) (fun y : Input Y s d => y.2 (z t))

theorem comm_le [Fintype X] (f : X → Y → Bool) (s d : ℕ)
    (z : (Fin s → Bool) ≃ Fin (2^s)) :
    detCommComplexity (table f s d z) ≤ s*detCommComplexity f+d+1 :=
  (computes (computes_min f) s d z).cost_le

end LogRank.RelayCost
