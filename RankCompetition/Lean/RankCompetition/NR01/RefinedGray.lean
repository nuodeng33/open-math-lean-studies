module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
A q-ary Gray path. Subtracting the next more significant digit
cancels all but one of the changes in a carry. The sum of the
resulting digits records the original residue modulo q.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
namespace RankCompetition.NR01.Refined
variable {m n q t k r : ℕ}

structure Gray (q t : ℕ) where
  word : ℕ → Fin t → ZMod q
  total : ∀ i < q^t, ∑ a, word i a = (i : ZMod q)
  inject : ∀ i < q^t, ∀ j < q^t, word i = word j → i = j
  step : ∀ i, i+1 < q^t → ∃ a, ∀ b, b ≠ a → word i b = word (i+1) b

def extend (g : Gray q t) (i : ℕ) : Fin (t+1) → ZMod q :=
  Fin.cons ((i : ZMod q) - (i/q : ℕ)) (g.word (i/q))

theorem move (g : Gray q t) (h : 0 < q) : Nonempty (Gray q (t+1)) := by
  have lo (i : ℕ) (hi : i < q^(t+1)) : i/q < q^t := (Nat.div_lt_iff_lt_mul h).mpr
    (by rwa [← pow_succ])
  have sum (i : ℕ) (hi : i < q^(t+1)) : ∑ a, extend g i a = (i : ZMod q) := by
    rw [Fin.sum_univ_succ]
    simp only [extend,Fin.cons_zero,Fin.cons_succ,g.total _ (lo i hi),sub_add_cancel]
  refine ⟨⟨extend g,sum,?_,?_⟩⟩
  · intro i hi j hj e
    have hh : i/q = j/q := by
      apply g.inject _ (lo _ hi) _ (lo _ hj)
      funext a
      simpa only [extend,Fin.cons_succ] using congrFun e a.succ
    have hc : (i : ZMod q) = j := (sum i hi).symm.trans (e ▸ sum j hj)
    have he : i%q = j%q := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
    exact (Nat.div_add_mod i q).symm.trans (by rw [hh,he,Nat.div_add_mod])
  intro i hi
  have hb := lo (i+1) hi
  by_cases hx : q ∣ i+1
  · have hd : (i+1)/q = i/q+1 := by simp [Nat.succ_div,hx]
    rw [hd] at hb
    obtain ⟨a,hs⟩ := g.step _ hb
    refine ⟨a.succ,?_⟩
    intro b
    cases b using Fin.cases with
    | zero =>
      intro _
      simp only [extend, Fin.cons_zero,hd,Nat.cast_add,Nat.cast_one]
      abel
    | succ b =>
      intro hn
      simpa only [extend,Fin.cons_succ,hd] using hs b (fun e => hn (congrArg Fin.succ e))
  have hd : (i+1)/q = i/q := by simp [Nat.succ_div,hx]
  refine ⟨0,?_⟩
  intro b
  cases b using Fin.cases with
  | zero => simp
  | succ b => simp [extend,hd]

theorem gray (hq : 0 < q) (t : ℕ) : Nonempty (Gray q t) := by
  induction t with
  | zero =>
    refine ⟨⟨fun _ _ => 0,?_,?_,?_⟩⟩
    · intro i hi; simp at hi; simp [show i = 0 by omega]
    · simp
    · simp
  | succ t ih => exact move ih.some hq

end RankCompetition.NR01.Refined
