import PgCell

namespace Crown
open Equiv Equiv.Perm

variable {A B : Type}

def move (f : A → Perm B) (s : Perm A) : Perm (A × B) where
  toFun x := (s x.1, f (s x.1) ((f x.1)⁻¹ x.2))
  invFun x := (s⁻¹ x.1, f (s⁻¹ x.1) ((f x.1)⁻¹ x.2))
  left_inv x := by simp
  right_inv x := by simp

theorem move_apply (f : A → Perm B) (s : Perm A) (a : A) (b : B) :
    move f s (a,b) = (s a, f (s a) ((f a)⁻¹ b)) := rfl

theorem move_mul (f : A → Perm B) (s t : Perm A) :
    move f (s*t) = move f s * move f t := by
  ext ⟨a,b⟩ <;> simp [move_apply]

theorem move_one (f : A → Perm B) : move f 1 = 1 := by
  ext ⟨a,b⟩ <;> simp [move_apply]

def level (G : Subgroup (Perm (A × B))) (f : A → Perm B) : Subgroup (Perm A) where
  carrier := {s | move f s ∈ G}
  one_mem' := by
    change move f 1 ∈ G
    rw [move_one]
    exact G.one_mem
  mul_mem' := by
    intro s t hs ht
    change move f (s*t) ∈ G
    rw [move_mul]
    exact G.mul_mem hs ht
  inv_mem' := by
    intro s hs
    exact G.inv_mem hs

variable [Fintype A] [DecidableEq A] {U W : Finset A}

theorem off_inv {s : Perm A} {g : Perm (A × B)}
    (hs : Lifts s g) (hr : Rest g Uᶜ) {i : A}
    (meet : ∀ a ∈ U, a ∈ W → a = i) {x : A × B}
    (h : x.1 ∉ W) (e : x.1 ≠ s i) : (g⁻¹ x).1 ∉ W := by
  intro hw
  by_cases hu : (g⁻¹ x).1 ∈ U
  · have j := meet _ hu hw
    have a := hs (g⁻¹ x)
    rw [j] at a
    apply e
    simpa using a
  · have a := hr (g⁻¹ x) (Finset.mem_compl.mpr hu)
    have t : x = g⁻¹ x := by simpa using a
    apply h
    exact (congrArg Prod.fst t).symm ▸ hw

end Crown
