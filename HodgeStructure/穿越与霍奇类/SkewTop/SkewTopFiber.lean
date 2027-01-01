import SkewTopComplete

namespace SkewTop

open Equiv Equiv.Perm
variable {n : ℕ}

def together (σ : Perm (Sites n)) :=
  ∀ i, (σ (i,false)).1 = (σ (i,true)).1

theorem both {σ : Perm (Sites n)} (h : together σ) (i : Fin n) :
    (σ (i,true)).2 = !(σ (i,false)).2 := by
  have hn : (σ (i,true)).2 ≠ (σ (i,false)).2 := by
    intro he
    have ht := σ.injective (Prod.ext (h i).symm he)
    exact (show true ≠ false by decide) (Prod.mk.inj ht).2
  generalize (σ (i,true)).2 = a at *
  generalize (σ (i,false)).2 = b at *
  cases a <;> cases b <;> simp_all

theorem fiber {σ : Perm (Sites n)} (h : together σ) (i : Fin n) (b : Bool) :
    σ (i,b) = ((σ (i,false)).1, switch (σ (i,false)).2 b) := by
  cases b
  · rw [off]
  · rw [on]
    exact Prod.ext (h i).symm (both h i)

theorem fiber_surj {σ : Perm (Sites n)} (h : together σ) :
    Function.Surjective (fun i => (σ (i,false)).1) := by
  intro j
  obtain ⟨⟨i,b⟩,he⟩ := σ.surjective (j,false)
  rw [fiber h] at he
  exact ⟨i,(Prod.mk.inj he).1⟩

end SkewTop
