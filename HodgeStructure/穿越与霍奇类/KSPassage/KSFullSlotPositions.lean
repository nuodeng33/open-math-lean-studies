import KSFullWeightedFibres

namespace KSSlot
open KSKoszul KSLevel KSWeighted
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {i j k : ℤ}

def position : Fin 4 → ℤ := ![-1,0,0,1]

theorem index (a : Fin 4) : position a = (wt a : ℤ)-1 := by fin_cases a <;> rfl

def base (M : Type) [AddCommGroup M] [Module ℂ M] : Weight M := fun n =>
  { carrier := {x | n≠0 → x=0}
    zero_mem' := fun _ => rfl
    add_mem' := fun a b h => by simp only [a h,b h,zero_add]
    smul_mem' := fun r _ a h => by rw [a h,smul_zero] }

def single (M : Type) [AddCommGroup M] [Module ℂ M] : Weight (Box M) := fun n =>
  { carrier := {x | ∀ a, position a ≠ n → x a = 0}
    zero_mem' := fun _ _ => rfl
    add_mem' := fun a b l h => by rw [Pi.add_apply,a l h,b l h,zero_add]
    smul_mem' := fun r _ a l h => by rw [Pi.smul_apply,a l h,smul_zero] }

def paired (M : Type) [AddCommGroup M] [Module ℂ M] : Weight (Both M) :=
  KSLevel.product (fun a n => single M (n-position a))

theorem access {x : Both M} :
    x ∈ paired M i ↔ ∀ a b, position a+position b ≠ i → x a b = 0 := by
  constructor
  · intro p a b h
    exact p a b (by omega)
  exact fun h a b v => h a b (by omega)

theorem col {x : Both M} (h : x ∈ paired M i) (a : Fin 4) : x a ∈ single M (i-position a) :=
  h a

theorem row {x : Both M} (h : x ∈ paired M i) (b : Fin 4) :
    (fun a => x a b) ∈ single M (i-position b) :=
  fun a u => access.mp h a b (by omega)

end
end KSSlot