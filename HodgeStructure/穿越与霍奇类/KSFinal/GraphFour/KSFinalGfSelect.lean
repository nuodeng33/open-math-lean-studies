import KSFinalGfTest

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {I J T K : Type*} {P : J → Type*}
    [DecidableEq I] [Fintype J] [Fintype K] [∀ j, Fintype (P j)]

def Possible (task : J → T) (want : K → T) (color : ∀ j, P j → I) (b : I → ℕ) :=
  ∃ z : ∀ j, P j → ℤ, cost color z ≤ b ∧ Balance task want z

def Reserve (task : J → T) (want : K → T) (color : ∀ j, P j → I) (b : I → ℕ) :=
  ∃ f : K → J, (∀ k, task (f k) = want k) ∧
     (∑ k, demand color (f k)) ≤ b

omit [DecidableEq I] [Fintype J] [Fintype K] in
theorem separate {task : J → T} {want : K → T} (w : Function.Injective want)
    {f : K → J} (e : ∀ k, task (f k) = want k) : Function.Injective f :=
  fun a b eq => w (by rw [← e a,← e b,eq])

variable (task : J → T) (want : K → T) (color : ∀ j, P j → I)

omit [DecidableEq I] [∀ j, Fintype (P j)] in
theorem subcount (f : K → J) (inj : Function.Injective f) (m : J → ℕ) :
    ∑ k, m (f k) ≤ ∑ j, m j := by
  classical
  rw [← sum_image (f := m) inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem choose_rows [∀ j, Nonempty (P j)] (w : Function.Injective want)
    {b : I → ℕ} (h : Possible task want color b) : Reserve task want color b := by
  obtain ⟨z,hz,e⟩ := h
  choose f p q using row task want w e
  refine ⟨f,p,fun i => ?_⟩
  let m : J → ℕ := fun j => ∑ s, if color j s = i then (z j s).natAbs else 0
  simp only [Finset.sum_apply]
  refine le_trans ?_ ((subcount f (separate w p) m).trans (hz i))
  apply sum_le_sum
  intro k _
  unfold demand m
  apply sum_le_sum
  intro s _
  split
  · exact Int.natAbs_pos.mpr (q k s)
  exact le_rfl

end GraphFour
end KSFinal
