import KSFinalGfWalk

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {J T : Type*} {P : J → Type*} [∀ j, Fintype (P j)]
    (task : J → T)

noncomputable def cut (t : T) (c : ∀ j, P j) : Ends T J P → ℤ := by
  classical
  exact fun
  | .inl a => if a=t then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr ⟨j,s⟩) =>
    if task j = t ∧ (Fintype.equivFin (P j) s).val ≤ (Fintype.equivFin (P j) (c j)).val
    then 1 else 0

open scoped Classical

theorem cut_line (t : T) (c : ∀ j, P j) (j : J) (n : ℕ) :
    cut task t c (line (P := P) task j n) =
      if task j = t ∧ n ≤ (Fintype.equivFin (P j) (c j)).val then 1 else 0 := by
  unfold line
  split
  · rename_i h
    simp [h,source,cut]
  split
  · simp [cut]
  rename_i no
  have strict := (Fintype.equivFin (P j) (c j)).isLt
  simp [sink,cut,show ¬ n ≤ (Fintype.equivFin (P j) (c j)).val by omega]

theorem cut_edge (t : T) (c : ∀ j, P j) (j : J) (s : P j) :
    jump task (cut task t c) j s = if task j = t ∧ s = c j then 1 else 0 := by
  unfold jump left right
  rw [cut_line,cut_line]
  by_cases e : task j = t
  · by_cases eq : s = c j
    · simp [e,eq]
    have ne : (Fintype.equivFin (P j) s).val ≠ (Fintype.equivFin (P j) (c j)).val :=
      fun h => eq ((Fintype.equivFin (P j)).injective (Fin.ext h))
    simp only [e,eq,true_and,ite_false]
    split <;> split <;> omega
  simp [e]

theorem cut_output (t : T) (c : ∀ j, P j) (u : T) :
    out (cut task t c) u = if u=t then 1 else 0 := by
  simp [out,source,sink,cut]

theorem proper [∀ j, Nonempty (P j)] (j : J) (s : P j) : left task j s ≠ right task j s := by
  let c : ∀ k, P k := Function.update (fun _ => Classical.choice inferInstance) j s
  have h : jump task (cut task (task j) c) j s = 1 := by simp [cut_edge,c]
  intro e
  simp [jump,e] at h

end GraphFour
end KSFinal
