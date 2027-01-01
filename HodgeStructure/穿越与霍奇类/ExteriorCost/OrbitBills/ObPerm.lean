import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace FullRows
open Finset

variable {T : Type} [Fintype T]

def clear (B : T → T → ℤ) := ∀ σ : Equiv.Perm T, ∑ i, B i (σ i) = 0

omit [Fintype T] in
theorem route {i j u v : T} (h : i≠j) (hu : u≠v) :
    ∃ σ : Equiv.Perm T, σ i=u ∧ σ j=v := by
  classical
  let e := Equiv.swap i u
  let f := Equiv.swap (e j) v
  have ee : e i = u := Equiv.swap_apply_left i u
  have ne : u ≠ e j := by rw [← ee]; exact fun hz => h (e.injective hz)
  refine ⟨e.trans f,?_,?_⟩
  · simp [ee,f,Equiv.swap_apply_def,ne,hu]
  · simp [f]

theorem change {i j : T} (h : i≠j) (f g : T → ℤ)
    (h0 : ∑ l, f l = ∑ l, g l) (he : ∀ l, l ≠ i → l ≠ j → f l = g l) :
    f i + f j = g i + g j := by
  classical
  have h1 : j ∈ (univ.erase i) := by simp [h.symm]
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ h1,← add_sum_erase _ _ h1] at h0
  have e : (∑ l ∈ (univ.erase i).erase j, f l) = ∑ l ∈ (univ.erase i).erase j, g l :=
    sum_congr (s₁ := (univ.erase i).erase j) (f := f) (g := g)
    rfl (fun a ha => he a ((mem_erase.mp (mem_erase.mp ha).2).1)
      (mem_erase.mp ha).1)
  omega

theorem difference {B : T → T → ℤ} (hz : clear B) (i j u v : T) :
    B i u - B j u = B i v - B j v := by
  classical
  by_cases hij : i=j
  · subst i; simp
  by_cases huv : u=v
  · subst u; rfl
  obtain ⟨σ,hi,hj⟩ := route hij huv
  have e := change hij (fun l => B l (σ l))
    (fun l => B l (((Equiv.swap i j).trans σ) l))
    (by rw [hz σ,hz ((Equiv.swap i j).trans σ)]) (by
      intro l a b
      simp [Equiv.swap_apply_def,a,b])
  simp [hi,hj] at e
  omega

end FullRows
