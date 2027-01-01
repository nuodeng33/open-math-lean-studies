import PgFrame

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type} [Fintype A] [DecidableEq A] {U W : Finset A}
  {g h : Perm (A × B)} {s t : Perm A} {i : A}

theorem root_inv (hs : Lifts s g) (hr : Rest g Uᶜ)
    (meet : ∀ a ∈ U, a ∈ W → a = i)
    (e : i ≠ s i) (b : B) : (g⁻¹ (i,b)).1 ∉ W := by
  have ne : (g⁻¹ (i,b)).1 ≠ i := by
    intro j
    have v := hs (g⁻¹ (i,b))
    rw [j] at v
    exact e (by simpa using v)
  intro hw
  apply ne
  by_cases hu : (g⁻¹ (i,b)).1 ∈ U
  · exact meet _ hu hw
  · have a := hr (g⁻¹ (i,b)) (Finset.mem_compl.mpr hu)
    have v : (i,b) = g⁻¹ (i,b) := by simpa using a
    exact (congrArg Prod.fst v).symm

theorem center (ht : Lifts t h) (hr : Rest h Wᶜ) (gr : Rest g Uᶜ)
    (meet : ∀ a ∈ W, a ∈ U → a = i) (e : i ≠ t i) (b : B) :
    (g*h*g⁻¹*h⁻¹) (i,b) = g (i,b) := by
  simp only [Perm.mul_apply]
  rw [gr.inv _ (Finset.mem_compl.mpr (root_inv ht hr meet e b))]
  simp

theorem outer (hs : Lifts s g) (ht : Lifts t h)
    (gr : Rest g Uᶜ) (hr : Rest h Wᶜ)
    (meet : ∀ a ∈ U, a ∈ W → a = i) {x : A × B}
    (hx : x.1 ≠ i) (hg : x.1 ≠ s i) (hh : x.1 ≠ t i) :
    (g*h*g⁻¹*h⁻¹) x = x := by
  simp only [Perm.mul_apply]
  by_cases hu : x.1 ∈ U
  · have hw : x.1 ∉ W := fun v => hx (meet _ hu v)
    rw [hr.inv x (Finset.mem_compl.mpr hw)]
    have e := off_inv hs gr meet hw hg
    rw [hr _ (Finset.mem_compl.mpr e)]
    simp
  · have e := off_inv ht hr (fun a v u => meet a u v) hu hh
    rw [gr.inv _ (Finset.mem_compl.mpr e)]
    simpa using gr x (Finset.mem_compl.mpr hu)

end Crown
