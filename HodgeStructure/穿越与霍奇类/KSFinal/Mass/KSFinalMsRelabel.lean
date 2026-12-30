import KSFinalMsRational
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


def relabel (π : Equiv.Perm (Fin n)) (x : Tensors I n) : Tensors I n :=
  fun t => x (t ∘ π)

omit [Fintype I] [DecidableEq I] in
theorem update_relabel (π : Equiv.Perm (Fin n)) (t : Index I n) (p : Fin n) (j : I) :
    (Function.update t (π p) j) ∘ π = Function.update (t ∘ π) p j := by
  funext q
  by_cases h : q=p
  · subst q;simp
  simp [h]

theorem relabel_move (π : Equiv.Perm (Fin n)) (x : Tensors I n)
    (i j : I) : move i j (relabel π x)=relabel π (move i j x) := by
  funext t
  change move i j (relabel π x) t=move i j x (t ∘ π)
  rw [move_sum,move_sum,Finset.sum_apply,Finset.sum_apply]
  symm
  apply Fintype.sum_equiv π
  intro p
  simp only [put,Function.comp_apply,relabel,update_relabel]

theorem relabel_fixed (π : Equiv.Perm (Fin n)) (u : I→ℚ) (x : Tensors I n)
    (h : fixed u x) : fixed u (relabel π x) := by
  intro i j
  rw [relabel_move,relabel_move,h i j]
  rfl

theorem send_two (p q : Fin (n+2)) (h : p≠q) :
    ∃ π : Equiv.Perm (Fin (n+2)), π p=0 ∧ π q=(0:Fin (n+1)).succ := by
  let τ := Equiv.swap p (0:Fin (n+2))
  have he : τ p=0 := Equiv.swap_apply_left _ _
  have hh : 0≠τ q := fun hn => h (τ.injective (he.trans hn))
  refine ⟨τ.trans (Equiv.swap (τ q) (0:Fin (n+1)).succ),?_,?_⟩
  · rw [Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hh (Fin.succ_ne_zero _).symm]
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

def prep (i : I) (t : Index I n) : Index I (n+1) :=
  Fin.cons (α:=fun _ => I) i t

def suffix (t : Index I (n+2)) : Index I n := fun r => t r.succ.succ

omit [Fintype I] [DecidableEq I] in
theorem reset_suffix (t : Index I (n+2)) (i : I) :
    prep i (prep i (suffix t))=reset t 0 (0:Fin (n+1)).succ i := by
  funext r
  refine Fin.cases ?_ (fun a => ?_) r
  · simp [prep,reset]
  refine Fin.cases ?_ (fun b => ?_) a
  · simp [prep,reset]
  simp [prep,reset,suffix,Fin.succ_succ_ne_one]

omit [Fintype I] [DecidableEq I] in
theorem reset_relabel (π : Equiv.Perm (Fin n)) (t : Index I n) (p q : Fin n) (j : I) :
    reset (t ∘ π.symm) (π p) (π q) j ∘ π = reset t p q j := by
  rw [reset,update_relabel,update_relabel]
  have he : (t ∘ π.symm) ∘ π=t := by ext;simp
  rw [he,reset]

def first (u : I→ℚ) (x : Tensors I (n+2)) : Tensors I n :=
  fun t => ∑ a, u a * x (prep a (prep a t))

omit [DecidableEq I] in
theorem relabel_first (u : I→ℚ) (x : Tensors I (n+2)) (t : Index I (n+2))
    (p q : Fin (n+2)) (π : Equiv.Perm (Fin (n+2)))
    (hp : π p=0) (hq : π q=(0:Fin (n+1)).succ) :
    first u (relabel π x) (suffix (t ∘ π.symm)) = contract u p q x t := by
  apply Finset.sum_congr rfl
  intro j _
  rw [reset_suffix,relabel,← hp,← hq,reset_relabel]

end Mass
end
end KSFinal
