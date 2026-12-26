module

public import RankCompetition.TR05.BandDivide

/-!
A numerical split condition. Any assignment with at most q pairs in
a row works, including empty rows. A single capacity inequality suffices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

variable {H R J : Type} {E : Chart H R} {C : Chart K Q}

variable {b k c q : ℕ}

theorem Fits.drop (h : Fits C (b+1)) : Fits C b := by
  obtain ⟨z,hz⟩ := h
  refine ⟨fun i => z i.succ,?_⟩
  intro w hw
  have he := hz (Fin.cons 0 w) (by rw [Fin.sum_univ_succ];simpa using hw)
  exact funext fun i => by simpa using congrFun he i.succ

theorem Fits.down (h : Fits C b) (hk : k ≤ b) : Fits C k := by
  induction b, hk using Nat.le_induction with
  | base => exact h
  | succ b _ ih => exact ih h.drop

theorem schedule (hc : 0 < c) (hq : k ≤ c*q) :
    ∃ a : Fin k → Fin c, ∀ b, (group a b).card ≤ q := by
  let f (i : Fin k) : Fin c := ⟨i.val % c,Nat.mod_lt _ hc⟩
  let g (i : Fin k) : Fin q := ⟨i.val / c,
    (Nat.div_lt_iff_lt_mul hc).mpr (by rw [mul_comm]; exact i.isLt.trans_le hq)⟩
  refine ⟨f,?_⟩
  intro b
  have hin : Set.InjOn g (↑(group f b) : Set (Fin k)) := by
    intro i hi l hl he
    have hd : i.val / c = l.val / c := congrArg Fin.val he
    have hm : i.val % c = l.val % c :=
      congrArg Fin.val (((in_group _ _ _).mp hi).trans ((in_group _ _ _).mp hl).symm)
    apply Fin.ext
    calc
      i.val = i.val % c + c * (i.val / c) := (Nat.mod_add_div ..).symm
      _ = l.val % c + c * (l.val / c) := by rw [hd,hm]
      _ = l.val := Nat.mod_add_div ..
  rw [← Fintype.card_fin q]
  exact card_le_card_of_injOn g (fun _ _ => mem_univ _) hin

theorem budget {u h M : ℕ} (hu : u ≤ k) (hv : u ≤ q)
    (ha : 0 < h) (hm : k * 2 + q * (2*h-1) ≤ M) :
    u * (2*h+1) + (k-u)*2 ≤ M := by
  have he := Nat.mul_le_mul_right (2*h-1) hv
  have ht : u*(2*h+1) = u*(2*h-1) + u*2 := by
    rw [← Nat.mul_add,show 2*h-1+2 = 2*h+1 by omega]
  omega

theorem balanced [Fintype R] [Fintype Q] [Fintype K] (s : Split E C (Fin c))
    (hc : 0 < c) (hq : k ≤ c*q) (hf : Fits C q)
    (ha : 0 < Fintype.card K)
    (hm : k * 2 + q * (2*Fintype.card K - 1) ≤ Fintype.card Q) :
    Fits E k := by
  obtain ⟨a,hw⟩ := schedule hc hq
  refine s.divide a (fun b => hf.down (hw b)) ?_
  intro b
  rw [card_compl,Fintype.card_fin]
  exact budget (by simpa using card_le_univ (group a b)) (hw b) ha hm

end RankCompetition.TR05.Confluence.Band
