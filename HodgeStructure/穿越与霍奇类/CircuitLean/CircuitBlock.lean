import CircuitExpand
import Mathlib.Tactic.Abel

/-! Count the coefficients of all distinguished self or edge rows once. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V]

omit [Fintype I] in
theorem pair_inj {i j l u : I} (hij : i ≤ j) (hlu : l ≤ u)
    (he : pair i j = pair l u) : (i,j) = (l,u) := by
  have ha : Hit (pair l u) {i} := he ▸ pair_hit i j
  have hb : Hit (pair i j) {l} := he.symm ▸ pair_hit l u
  have h1 : l ≤ i := by
    rcases pair_shape ha with a|a
    · exact le_of_eq (singleton_injective a).symm
    · exact hlu.trans_eq (singleton_injective a).symm
  have h2 : i ≤ l := by
    rcases pair_shape hb with a|a
    · exact le_of_eq (singleton_injective a).symm
    · exact hij.trans_eq (singleton_injective a).symm
  obtain rfl := le_antisymm h2 h1
  have hj : j = u := by simpa using congrArg (fun m : Row I => m.1 i) he
  rw [hj]

def half (E : I → I → V) := ∑ i, ∑ j, if i < j then E i j else 0

theorem sum_half (f : Row I → V) :
    combine f (residual 1) = (∑ i, f (pair i i)) + half (fun i j => f (pair i j)) := by
  classical
  let A := (univ : Finset (I × I)).filter fun x => x.1 ≤ x.2
  let B := (univ : Finset (Row I)).filter fun m => ∃ i j, m = pair i j
  have hm : combine f (residual 1) = ∑ m ∈ B, f m := by
    unfold combine
    unfold B
    rw [sum_filter]
    apply sum_congr rfl
    intro m _
    unfold residual
    split <;> simp
  have hs : ∑ q ∈ A, f (pair q.1 q.2) = ∑ m ∈ B, f m := by
    apply sum_bij (fun q _ => pair q.1 q.2)
    · intro q _
      exact mem_filter.mpr ⟨mem_univ _,q.1,q.2,rfl⟩
    · rintro ⟨i,j⟩ hij ⟨l,u⟩ hlu e
      exact pair_inj (mem_filter.mp hij).2 (mem_filter.mp hlu).2 e
    · intro m hm
      obtain ⟨i,j,rfl⟩ := (mem_filter.mp hm).2
      rcases le_total i j with le|le
      · exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,le⟩,rfl⟩
      · exact ⟨(j,i),mem_filter.mpr ⟨mem_univ _,le⟩,pair_symm _ _⟩
    · exact fun _ _ => rfl
  rw [hm,←hs]
  unfold A half
  rw [sum_filter,Fintype.sum_prod_type,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e : ∑ j, (if i = j then f (pair i j) else 0) = f (pair i i) := by simp
  rw [←e,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with lt|eq|lt
  · simp [lt,lt.ne,lt.le]
  · simp [eq]
  · simp [lt.not_ge,lt.asymm,lt.ne.symm]

theorem sum_two (D : I → I → V) :
    (∑ i, D i i) + half (fun i j => D i j + D j i) = ∑ i, ∑ j, D i j := by
  unfold half
  have he : (∑ i, ∑ j, if i < j then D i j + D j i else 0) =
      (∑ i, ∑ j, if i < j then D i j else 0) +
      (∑ i, ∑ j, if i < j then D j i else 0) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    split <;> simp
  rw [he,sum_comm (f := fun i j => if i < j then D j i else 0),
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have e : ∑ j, (if i = j then D i j else 0) = D i i := by simp
  rw [←e,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with lt|eq|lt
  · simp [lt,lt.ne,lt.asymm]
  · simp [eq]
  · simp [lt,lt.asymm,lt.ne.symm]

end
end CircuitLabels
