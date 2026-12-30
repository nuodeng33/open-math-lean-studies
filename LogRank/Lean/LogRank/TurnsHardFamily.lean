module

public import LogRank.TurnsHardBase
public import LogRank.TurnsFuse

/-! One table works for every admissible ordered list. In reverse order
the addresses can be sent explicitly, followed by the bit at the bottom. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset LogRankConjecture
open scoped Classical
variable {X Y : Type} {k N w : ℕ} {l : List ℕ} {f : X → Y → Bool}

theorem first_reverse : Play [1] (Function.swap firstTable) := by
  refine lead (I := Bool) (by simp) id (fun b i _ => firstTable i b) ?_ (fun _ _ => rfl)
  exact fun b => Play.done (fun i => firstTable i b) (fun _ _ => rfl)

theorem indexed_reverse (N : ℕ) (h : Play l (Function.swap f)) :
    Play (height N :: l) (Function.swap (indexed N f)) := by
  have hn : Fintype.card (Fin N) ≤ 2^height N :=
    (Fintype.card_fin _).trans_le (lt_two_height _).le
  refine lead hn Prod.fst (fun i u z => f z.2 (u i)) ?_ (fun _ _ => rfl)
  exact fun i => h.pull (fun u : Fin N → Y => u i) (fun p : Fin N × X => p.2)

/-- The decoder can pass its answer on whenever the list has to be padded. -/
theorem Play.extend_ones (h : Play l f) (d : ℕ) :
    Play (l ++ List.replicate d 1) f := by
  induction h with
  | @done A B g out he =>
    cases d with
    | zero => exact Play.done out he
    | succ d =>
      rw [List.nil_append,List.replicate_succ]
      exact lead (I := Bool) (by simp) out (fun b _ _ => b) (fun b => Play.const _ b) he
  | send first g _ he ih => exact Play.send first g ih he

theorem Resistant.exclude [Fintype X] [Fintype Y] [Nonempty Y]
    (h : Resistant f k N) (hl : l.length = k) (hw : ∀ w ∈ l, 4*(w+2) < N) :
    ¬ Play l f := by
  intro hp
  have hy : 0 < Fintype.card Y := Fintype.card_pos
  exact h l hl hw univ univ (by rw [card_univ]; omega) (by rw [card_univ]; omega)
    (hp.pull Subtype.val Subtype.val)

theorem Resistant.exclude_short [Fintype X] [Fintype Y] [Nonempty Y]
    (h : Resistant f k N) (hn : 12 < N) (hl : l.length ≤ k)
    (hw : ∀ w ∈ l, 4*(w+2) < N) : ¬ Play l f := by
  intro hp
  apply h.exclude (l := l ++ List.replicate (k-l.length) 1) _ _ (hp.extend_ones _)
  · rw [List.length_append,List.length_replicate]
    omega
  intro w h'
  rcases List.mem_append.mp h' with hw'|hw'
  · exact hw w hw'
  have hh : w = 1 := (List.mem_replicate.mp hw').2
  omega

theorem hard_family (k : ℕ) (hn : 0 < N) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
      (f : X → Y → Bool),
      (commMatrix f).rank = N^k ∧ PaddedIdentity f (N^k) ∧
      Computes f (k*height N+2) ∧
      Play (List.replicate k (height N) ++ [1]) (Function.swap f) ∧ Resistant f k N := by
  induction k with
  | zero =>
    rw [pow_zero,Nat.zero_mul,Nat.zero_add]
    exact ⟨Fin 5,Bool,inferInstance,inferInstance,inferInstance,inferInstance,
      firstTable,first_rank,first_minor,first_short,first_reverse,first_resists N⟩
  | succ k ih =>
    obtain ⟨X,Y,_,_,_,_,f,hr,hi,hc,hp,hh⟩ := ih
    let _ : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
    have hf := hi.step hn
    rw [pow_succ',List.replicate_succ,List.cons_append]
    refine ⟨Fin N → Y,Fin N × X,inferInstance,inferInstance,inferInstance,inferInstance,
      indexed N f,le_antisymm ((indexed_rank N f).trans_eq (by rw [hr])) hf.rank,
      hf,?_,indexed_reverse N hp,hh.step⟩
    rw [Nat.succ_mul,show k*height N+height N+2 = height N+(k*height N+2) by omega]
    exact indexed_computes hn hc

end LogRank.Turns
