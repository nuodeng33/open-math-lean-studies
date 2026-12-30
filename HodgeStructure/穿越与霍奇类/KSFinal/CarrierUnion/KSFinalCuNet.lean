import KSFinalCuUse

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I J : Type*} {P : J → Type*}
    [DecidableEq I] [Fintype J] [∀ j, Fintype (P j)]

theorem subadd (color : ∀ j, P j → I) (z u : ∀ j, P j → ℤ) :
    cost color (z+u) ≤ cost color z + cost color u := by
  intro i
  rw [Pi.add_apply]
  unfold cost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro s _
  split
  · exact Int.natAbs_add_le _ _
  simp

theorem cost_neg (color : ∀ j, P j → I) (z : ∀ j, P j → ℤ) :
    cost color (-z) = cost color z := by
  funext i
  simp [cost]

omit [DecidableEq I] in
theorem value_add (d z u : ∀ j, P j → ℤ) :
    value d (z+u) = value d z + value d u := by
  simp [value,add_mul,sum_add_distrib]

omit [DecidableEq I] in
theorem value_neg (d z : ∀ j, P j → ℤ) : value d (-z) = -value d z := by
  simp [value,sum_neg_distrib]

theorem take_one (color : ∀ j, P j → I) (d : ∀ j, P j → ℤ)
    (k : J) (s : P k) :
    ∃ z : ∀ j, P j → ℤ, cost color z = one (color k s) ∧ value d z = d k s := by
  classical
  let z : ∀ j, P j → ℤ := fun j a => if Sigma.mk j a = Sigma.mk k s then 1 else 0
  have off (j : J) (a : P j) (e : j ≠ k) : z j a = 0 :=
    ite_eq_right (fun h => e (congrArg Sigma.fst h))
  have own (a : P k) : z k a = if a = s then 1 else 0 := by simp [z]
  refine ⟨z,?_,?_⟩
  · funext i
    unfold cost
    rw [sum_eq_single k]
    · rw [sum_eq_single s]
      · simp [own,one]
      · intro a _ ne
        simp [own,ne]
      simp
    · intro j _ ne
      simp [fun a => off j a ne]
    simp
  unfold value
  rw [sum_eq_single k]
  · rw [sum_eq_single s]
    · simp [own]
    · intro a _ ne
      simp [own,ne]
    simp
  · intro j _ ne
    simp [fun a => off j a ne]
  simp

theorem net (color : ∀ j, P j → I) (d : ∀ j, P j → ℤ)
    {b : I → ℕ} {m : ℤ} (w : Use (offers color d) b m) : Feasible color d m b := by
  induction w with
  | nil => exact ⟨0,by intro i; simp [cost],by simp [value]⟩
  | take p =>
    obtain ⟨j,s,rfl,h⟩ := p
    obtain ⟨z,c,e⟩ := take_one color d j s
    rcases h with rfl|rfl
    · exact ⟨z,c.le,e⟩
    exact ⟨-z,by rw [cost_neg,c],by rw [value_neg,e]⟩
  | add _ _ a b =>
    obtain ⟨z,c,e⟩ := a
    obtain ⟨u,k,f⟩ := b
    exact ⟨z+u,(subadd _ _ _).trans (add_le_add c k),by rw [value_add,e,f]⟩
  | grow _ h a =>
    obtain ⟨z,c,e⟩ := a
    exact ⟨z,c.trans h,e⟩

theorem use_iff (color : ∀ j, P j → I) (d : ∀ j, P j → ℤ)
    (m : ℤ) (b : I → ℕ) : Use (offers color d) b m ↔ Feasible color d m b := by
  refine ⟨net color d,?_⟩
  rintro ⟨z,c,rfl⟩
  exact (unroll color d z).grow c

end CarrierUnion
end KSFinal
