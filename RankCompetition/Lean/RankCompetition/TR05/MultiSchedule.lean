module

public import RankCompetition.TR05.MultiReady

/-!
Assign tensor labels cyclically to the coefficient rows. The two
distinguished labels each use one position among the q available
on their respective row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


theorem schedule {r c q : ℕ} (H : Labels (Fin r))
    (ha : H.a.val = 0) (hb : H.b.val = 1)
    (hc : 2 ≤ c) (hq : r ≤ c*q) :
    ∃ P : Plan (Fin r) (Fin c), Bound H P q := by
  have hp : 0 < c := by omega
  let f (i : Fin r) : Fin c := ⟨i.val % c,Nat.mod_lt _ hp⟩
  let g (i : Fin r) : Fin q := ⟨i.val / c,
    (Nat.div_lt_iff_lt_mul hp).mpr (by rw [mul_comm]; exact i.isLt.trans_le hq)⟩
  have hne : f H.a ≠ f H.b := by
    intro e
    have he := congrArg Fin.val e
    simp [f,ha,hb,Nat.mod_eq_of_lt (show 1 < c by omega)] at he
  let P : Plan (Fin r) (Fin c) := ⟨f H.a,f H.b,hne,f⟩
  refine ⟨P,?_⟩
  intro j
  let A := univ.filter fun i => f i = j
  have hcard : A.card ≤ q := by
    have hin : Set.InjOn g (↑A : Set (Fin r)) := by
      intro i hi l hl he
      have hd : i.val / c = l.val / c := congrArg Fin.val he
      have hm : i.val % c = l.val % c :=
        congrArg Fin.val ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm)
      apply Fin.ext
      calc
        i.val = i.val % c + c * (i.val / c) := (Nat.mod_add_div ..).symm
        _ = l.val % c + c * (l.val / c) := by rw [hd,hm]
        _ = l.val := Nat.mod_add_div ..
    rw [← Fintype.card_fin q]
    exact card_le_card_of_injOn g (fun _ _ => mem_univ _) hin
  have hs : P.row H j ⊆ A :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  split
  next h =>
    obtain ⟨i,hi,hn⟩ : ∃ i, i ∈ A ∧ i ∉ H.s := by
      rcases h with h|h
      · exact ⟨H.a,mem_filter.mpr ⟨mem_univ _,h.symm⟩,H.ha⟩
      · exact ⟨H.b,mem_filter.mpr ⟨mem_univ _,h.symm⟩,H.hb⟩
    have he : P.row H j ⊂ A :=
      ⟨hs,fun hsub => hn (P.subset H j (hsub hi))⟩
    exact (card_lt_card he).trans_le hcard
  · exact (Nat.add_zero _).le.trans ((card_le_card hs).trans hcard)

end Growth
end RankCompetition.TR05.Group
