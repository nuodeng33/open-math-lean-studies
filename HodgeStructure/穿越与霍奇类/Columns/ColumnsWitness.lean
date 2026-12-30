import ColumnsAll

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

theorem make (g : valid m u) :
    ∃ As : List (Col (Fin m)), As.map Col.n = u ∧
      ∀ c ∈ As, Function.Injective c.put := by
  induction u with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons q u ih =>
    obtain ⟨t,h⟩ := intro_head g
    obtain ⟨As,s,r⟩ := ih h
    let C : Col (Fin m) := ⟨q,Fin.castLE t⟩
    refine ⟨C::As,by rw [List.map_cons,s],?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with a|a
    · subst c
      intro x y w
      exact Fin.ext (congrArg (fun a : Fin q => a.val) w)
    · exact r c a

theorem minimum (g : valid m u) :
    ∃ As : List (Col (Fin m)), As.map Col.n = u ∧
    let n := tally As univ
    (m.factorial:ℤ) * (chart (fun q => (q:ℤ)-m) u).coeff m ≤ n ∧
    n ≤ (m.factorial:ℤ) * (chart Nat.cast u).coeff m ∧
    ∀ cs : List (Col (Fin m)), cs.map Col.n = u → n ≤ tally cs univ := by
  obtain ⟨As,w,h⟩ := make g
  refine ⟨As,w,?_⟩
  dsimp only
  have t := best (s:=univ) (Cs:=As) (by rw [w,card_univ,Fintype.card_fin]; exact g) rfl h
  simp only [w,card_univ,Fintype.card_fin] at t
  refine ⟨t.1,t.2.1,?_⟩
  intro cs hc
  exact (best (s:=univ) (Cs:=cs) (by rw [hc,card_univ,Fintype.card_fin]; exact g)
    (w.trans hc.symm) h).2.2

end Columns
