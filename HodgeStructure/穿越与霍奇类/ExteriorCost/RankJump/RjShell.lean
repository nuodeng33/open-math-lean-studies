import RjSplit
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace RankJump

variable {ι : Type} [LinearOrder ι] [Fintype ι]

def shell (ι : Type) [LinearOrder ι] [Fintype ι] (k r : ℕ) : Finset (Word ι) := by
  classical
  exact (sector ι k).filter (outskirts r)

theorem mem_shell {x : Word ι} {k r : ℕ} :
    x ∈ shell ι k r ↔ wt x = k ∧ outskirts r x := by
  classical
  rw [shell,Finset.mem_filter,mem_sector]

def stamp {r : ℕ} (x : Word ι) (i : ι) : Fin (2*r+1) :=
  ⟨min (ofLex x i) (2*r), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem recover {r : ℕ} {x y : Word ι} (hx : outskirts r x)
    (hw : wt x = wt y) (he : stamp (r := r) x = stamp y) : x = y := by
  obtain ⟨i,hi⟩ := hx
  have same (j : ι) (hj : j ≠ i) : ofLex x j = ofLex y j := by
    have e := congrArg Fin.val (congrFun he j)
    change min (ofLex x j) (2*r) = min (ofLex y j) (2*r) at e
    have g := hi j hj
    omega
  have rest : ∑ j ∈ Finset.univ.erase i, ofLex x j =
      ∑ j ∈ Finset.univ.erase i, ofLex y j := by
    exact Finset.sum_congr rfl (fun j h => same j (Finset.mem_erase.mp h).1)
  apply ofLex.injective
  funext j
  by_cases hj : j = i
  · subst j
    unfold wt at hw
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (ofLex y) (Finset.mem_univ i), rest] at hw
    exact Nat.add_right_cancel hw
  · exact same j hj

theorem shell_bound (k r : ℕ) :
    (shell ι k r).card ≤ (2*r+1)^(Fintype.card ι) := by
  let s := shell ι k r
  have f : Function.Injective (fun x : s => stamp (r := r) x.val) := by
    intro x y e
    obtain ⟨hx,h⟩ := mem_shell.mp x.property
    exact Subtype.ext (recover h (hx.trans (mem_shell.mp y.property).1.symm) e)
  have a := Fintype.card_le_of_injective _ f
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at a
  exact a

end RankJump
