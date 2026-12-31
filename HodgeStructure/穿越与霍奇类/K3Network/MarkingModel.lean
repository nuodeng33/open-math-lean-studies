import MarkingTravel
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace K3Marking

open Module LinearMap

abbrev Half (n : ℕ) := Fin n → F
abbrev Split (n : ℕ) := Half n × Module.Dual F (Half n)

variable {n : ℕ}

def cross (x y : Split n) : F := x.2 y.1 + y.2 x.1

def bil (n : ℕ) : LinearMap.BilinForm F (Split n) :=
  LinearMap.mk₂ F cross
    (by intro x y z; simp only [cross, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; rw [add_add_add_comm])
    (by intro c x y; simp [cross, mul_add])
    (by intro x y z; simp only [cross, Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]; rw [add_add_add_comm])
    (by intro c x y; simp [cross, mul_add])

theorem separates {x : Split n} (h : ∀ y : Split n, cross x y = 0) :
    x = 0 := by
  refine Prod.ext ?_ ?_
  · exact (Module.forall_dual_apply_eq_zero_iff F x.1).mp fun a =>
      by simpa [cross] using h (0,a)
  · exact LinearMap.ext fun a => by simpa [cross] using h (a,0)

def model (n : ℕ) : Form (Split n) where
  b := bil n
  q := fun x => x.2 x.1
  sym := fun x y => add_comm (x.2 y.1) (y.2 x.1)
  alt := fun x => Form.twice (x.2 x.1)
  polar := by
    intro x y
    change (x.2 + y.2) (x.1+y.1) = _ + _ + cross x y
    simp only [cross, LinearMap.add_apply, map_add]
    ac_rfl
  nd := by
    refine ⟨fun x h => separates h,?_⟩
    intro x h
    apply separates
    intro y
    exact (add_comm _ _).trans (h y)

def base (n : ℕ) : Submodule F (Split n) :=
  (LinearMap.inl F (Half n) (Module.Dual F (Half n))).range

theorem dim_split (n : ℕ) : finrank F (Split n) = 2*n := by
  rw [finrank_prod, Subspace.dual_finrank_eq, finrank_pi, Fintype.card_fin]
  omega

theorem base_model (n : ℕ) : (model n).Maximal n (base n) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rfl
  · rw [base, LinearMap.finrank_range_of_inj LinearMap.inl_injective, finrank_pi,
      Fintype.card_fin]

theorem marked_dimension (n : ℕ) :
    (model n).FixesSign (base n) ∧
    ∀ M : Submodule F (Split n), (model n).FixesSign M → n ≤ finrank F M := by
  have h := base_model n
  refine ⟨((model n).criterion (dim_split n) _ h.2.le).mpr h,?_⟩
  intro M hm
  by_cases hle : finrank F M ≤ n
  · exact (((model n).criterion (dim_split n) M hle).mp hm).2.ge
  · omega

theorem quartic_mark :
    (model 10).FixesSign (base 10) ∧
    (∀ M : Submodule F (Split 10), (model 10).FixesSign M → 10 ≤ finrank F M) ∧
    (∀ A B : Submodule F (Split 10),
      (model 10).Maximal 10 A → (model 10).Maximal 10 B →
      (∃ us : List (Split 10), (∀ u ∈ us, (model 10).q u = 1) ∧
        (model 10).follow A us = B ∧ us.length + finrank F ↥(A ⊓ B) = 10) ∧
      (∀ us : List (Split 10), (∀ u ∈ us, (model 10).q u = 1) →
        (model 10).follow A us = B →
        ∃ k : ℕ, us.length + finrank F ↥(A ⊓ B) = 10 + 2*k)) :=
  ⟨(marked_dimension 10).1, (marked_dimension 10).2,
   fun _ _ ha hb => (model 10).distance (dim_split 10) ha hb⟩

end K3Marking
