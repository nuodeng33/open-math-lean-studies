module

public import ProjectiveSections.Survival

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module

variable {K σ τ : Type} [Field K] [CharZero K] {S : Directions K}
  {x : σ → K} {y : τ → K}

def joint (S : Directions K) (x : σ → K) (y : τ → K) :=
  finrank K ↥(S.map ((axes x).prod (axes y)))

def segre (x : σ → K) (y : τ → K) (a : σ × τ) := x a.1 * y a.2

def value (a : K) : Diff K →ₗ[K] K where
  toFun d := d a
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

variable [Fintype σ] [Fintype τ]

theorem joint_eq (S : Directions K) (x : σ → K) (y : τ → K) :
    joint S x y = variation S x + variation (S ⊓ (axes x).ker) y :=
  by
    let W := (S ⊓ (axes x).ker).map (axes y)
    have : FiniteDimensional K W := FiniteDimensional.of_injective W.subtype W.subtype_injective
    exact image_pair S (axes x) (axes y)

theorem joint_swap (S : Directions K) (x : σ → K) (y : τ → K) :
    joint S x y = joint S y x := by
  apply le_antisymm
  · apply image_le S ((axes y).prod (axes x))
    intro d _ eq
    exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  apply image_le S ((axes x).prod (axes y))
  intro d _ eq
  exact Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)

theorem segre_le (S : Directions K) (x : σ → K) (y : τ → K) :
    variation S (segre x y) ≤ joint S x y := by
  apply image_le S ((axes x).prod (axes y))
  intro d _ eq
  have left : ∀ i, d (x i) = 0 := congrFun (congrArg Prod.fst eq)
  have right : ∀ i, d (y i) = 0 := congrFun (congrArg Prod.snd eq)
  funext a
  change d (x a.1*y a.2) = 0
  rw [d.leibniz,left,right,smul_zero,smul_zero,zero_add]

theorem segre_lower (S : Directions K) {i : σ} {j : τ} (hx : x i ≠ 0) (hy : y j ≠ 0) :
    joint S x y ≤ variation S (segre x y)+1 := by
  let f := axes (segre x y)
  let g := value (x i)
  let W := (S ⊓ f.ker).map g
  have : FiniteDimensional K W := FiniteDimensional.of_injective W.subtype W.subtype_injective
  have rank : finrank K ↥((S ⊓ f.ker).map g) ≤ 1 := by
    simpa using (Submodule.finrank_le ((S ⊓ f.ker).map g))
  apply le_trans _ (Nat.add_le_add_left rank (variation S (segre x y)))
  rw [variation,←image_pair S f g]
  apply image_le
  intro d _ eq
  have zero : d (x i) = 0 := congrArg Prod.snd eq
  have all (a : σ) (b : τ) : d (x a * y b) = 0 := congrFun (congrArg Prod.fst eq) (a,b)
  have right (b : τ) : d (y b) = 0 := by
    have he := all i b
    rw [d.leibniz,zero,smul_zero,add_zero] at he
    exact (smul_eq_zero.mp he).resolve_left hx
  refine Prod.ext (funext fun a => ?_) (funext right)
  have he := all a j
  rw [d.leibniz,right,smul_zero,zero_add] at he
  exact (smul_eq_zero.mp he).resolve_left hy

end
end MultiplicationBudget.ProjectiveSections
