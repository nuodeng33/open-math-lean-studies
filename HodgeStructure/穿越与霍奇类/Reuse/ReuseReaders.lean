import ReuseSlots

open Module
open scoped Classical
noncomputable section
namespace Reuse

variable {K J V : Type*} [Field K] [AddCommGroup V] [Module K V]


variable [Fintype J]
abbrev Tape (K V J : Type*) [Field K] [AddCommGroup V] [Module K V] [Fintype J] :=
   PiTensorProduct K (fun _ : Slots J => V)

def encode (K : Type*) [Field K] [Module K V] (x : J → V) : J → Tape K V J :=
   fun j => pure K (Slots J) (x j)

theorem reader {x : J → V} {mark : Dual K V} (hm : ∀ i, mark (x i) = 1)
    (inj : Function.Injective x) (i : J) :
    ∃ f : Dual K (Tape K V J), f (encode K x i) = 1 ∧
        ∀ j, i ≠ j → f (encode K x j) = 0 := by
  obtain ⟨h,ne,onto⟩ := slots i
  choose r hit miss using (fun a => separate hm inj i (h a) (ne a))
  refine ⟨functional r,?_,?_⟩
  · rw [encode, functional_eval]
    exact Finset.prod_eq_one (fun a _ => hit a)
  · intro j hij
    obtain ⟨a,ha⟩ := onto j hij
    subst j
    rw [encode, functional_eval]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (miss a)

end Reuse
end
