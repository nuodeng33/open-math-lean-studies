import EdgeCodeBudget

namespace EdgeCode

variable {V : Type*}

def edgeKernel (E : V → V → Prop) : Submodule Bit (V → Bit) where
  carrier := {x | ∀ i j, E i j → x i = x j}
  add_mem' := by
    intro x y hx hy i j he
    exact congrArg₂ (· + ·) (hx i j he) (hy i j he)
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := by
    intro a x hx i j he
    exact congrArg (a • ·) (hx i j he)

def linked (E : V → V → Prop) (root : V) := ∀ i, Relation.ReflTransGen E root i

variable {E : V → V → Prop} {root : V}

theorem propagation (he : linked E root) {x : V → Bit} (hx : x ∈ edgeKernel E) :
    ∀ i, x i = x root := by
  intro i
  induction he i with
  | refl => rfl
  | tail _ h ih => exact (hx _ _ h).symm.trans ih

theorem constants (he : linked E root) {x : V → Bit} (hx : x ∈ edgeKernel E) :
    x = 0 ∨ x = (fun _ => 1) := by
  rcases two_cases (x root) with h | h
  · exact Or.inl (funext (fun i => (propagation he hx i).trans h))
  · exact Or.inr (funext (fun i => (propagation he hx i).trans h))

theorem ones_cost [Fintype V] : cost (lift (fun _ : V => 1)) = Fintype.card V := by
  have ho : (1 : Bit).val = 1 := by decide
  simp [cost, lift, ho]

theorem sharp [Fintype V] (he : linked E root) (k : ℕ) :
    complete (edgeKernel E) k ↔ Fintype.card V ≤ k := by
  refine ⟨?_, all_slots⟩
  apply strict_budget (x := fun _ => 1)
  · exact fun _ _ _ => rfl
  · intro hx
    exact one_ne_zero (congrFun hx root)
  intro y hy
  rcases constants he hy with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [h, ones_cost])

end EdgeCode
