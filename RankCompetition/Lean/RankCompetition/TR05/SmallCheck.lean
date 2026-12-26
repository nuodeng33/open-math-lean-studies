module

public import RankCompetition.TR05.Ranked
public import Mathlib.Data.Fin.Tuple.Sort

/-!
A finite exhaustive check on sorted format vectors. All modes at least
as large as the rank are already covered analytically, so the remaining
enumeration is finite for any prescribed order and rank.
-/

@[expose] public section
set_option autoImplicit false
open Finset
namespace RankCompetition.TR05.Radix

variable {d : ℕ}

def allBetween (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range' lo (hi-lo)).all f

theorem between_sound {lo hi j : ℕ} {f : ℕ → Bool} (h : allBetween lo hi f = true)
    (hj : lo ≤ j) (hk : j < hi) : f j = true :=
  List.all_eq_true.mp h j (by rw [List.mem_range'_1]; omega)

def allSorted : (d : ℕ) → ℕ → ℕ → ((Fin d → ℕ) → Bool) → Bool
  | 0,_,_,p => p Fin.elim0
  | d+1,lo,hi,p => allBetween lo hi (fun a =>
      allSorted d a hi fun v => p (Fin.cons a v))

theorem sorted_sound {lo hi : ℕ} {p : (Fin d → ℕ) → Bool}
    (h : allSorted d lo hi p = true) {v : Fin d → ℕ}
    (hm : Monotone v) (hl : ∀ i, lo ≤ v i) (hr : ∀ i, v i < hi) : p v = true := by
  induction d generalizing lo with
  | zero =>
    rw [show v = Fin.elim0 by ext i; exact Fin.elim0 i]
    exact h
  | succ d ih =>
    have h' := between_sound (f:=fun a =>
      allSorted d a hi fun v => p (Fin.cons a v)) h (hl 0) (hr 0)
    have ht := ih h' (v:=Fin.tail v) (fun _ _ h => hm (Nat.succ_le_succ h))
      (fun i => hm (Fin.zero_le i.succ)) (fun i => hr i.succ)
    simpa using ht

abbrev Table (d : ℕ) := List ((Fin d → ℕ) × ℕ)

def limit (n : Fin d → ℕ) (R : ℕ) : ℕ :=
  min R (((List.finRange d).map n).prod /
    (1+((List.finRange d).map (fun i => n i - 1)).sum))

def allows (rows : Table d) (n : Fin d → ℕ) (r : ℕ) : Bool :=
  (List.finRange d).any (fun j => decide (r ≤ n j)) ||
  rows.any fun p => decide (r ≤ p.2+2) &&
    (List.finRange d).all (fun i => decide (p.1 i ≤ n i))

def complete (rows : Table d) (R : ℕ) : Bool :=
  allSorted d 2 R fun n => allows rows n (limit n R)

def Enough (m : Fin d → ℕ) (r : ℕ) : Prop :=
  ∃ k, Ranked m k ∧ r ≤ k+2

theorem limit_le {R r : ℕ} {n : Fin d → ℕ} (hr : r ≤ R)
    (hc : r * (1 + ∑ i, (n i - 1)) ≤ ∏ i, n i) : r ≤ limit n R := by
  refine le_min hr ?_
  rw [← List.prod_toFinset _ (List.nodup_finRange d),
    ← List.sum_toFinset _ (List.nodup_finRange d),List.toFinset_finRange]
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hc

theorem complete_sound {R r : ℕ} {rows : Table d} (hl : complete rows R = true)
    (ht : ∀ p ∈ rows, Ranked p.1 p.2)
    (n : Fin d → ℕ) (hn : ∀ j, 2 ≤ n j) (hr : r ≤ R)
    (hs : ∀ j, n j < r)
    (hc : r * (1 + ∑ i, (n i - 1)) ≤ ∏ i, n i) :
    ∃ (m : Fin d → ℕ) (σ : Fin d ↪ Fin d), Enough m r ∧ ∀ i, m i ≤ n (σ i) := by
  let σ := Tuple.sort n
  let v := n ∘ σ
  have he := sorted_sound (p:=fun v => allows rows v (limit v R)) hl
    (v:=v) (Tuple.monotone_sort n) (fun i => hn _) (fun i => lt_of_lt_of_le (hs _) hr)
  have hle : r ≤ limit v R := by
    apply limit_le hr
    unfold v
    simp only [Function.comp_apply,Equiv.sum_comp σ (fun i => n i - 1),
      Equiv.prod_comp σ n]
    exact hc
  simp only [allows,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
    List.all_eq_true,decide_eq_true_eq,List.mem_finRange,true_and,forall_const] at he
  rcases he with ⟨i,hi⟩ | ⟨p,hp,hk,h⟩
  · exact False.elim ((hs (σ i)).not_ge (hle.trans hi))
  exact ⟨p.1,σ.toEmbedding,⟨p.2,ht p hp,hle.trans hk⟩,h⟩

end RankCompetition.TR05.Radix
