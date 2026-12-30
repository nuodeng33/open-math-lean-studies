import KSFullPartialEquivalence

namespace KSActiveLabel
open Filter Topology KSRegular KSLocalMove KSPartial
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open scoped Classical
variable {I M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {D : V → I → M →+ M} {p : V} {c : I}

structure Family (p : V) (A : Weight M) (D : V → I → M →+ M) (c : I) where
  L : V → I → Module.End ℂ M
  grade : ∀ z i n x, x ∈ A n → L z i x ∈ A (n+(-1))
  regular : ∀ᶠ z in 𝓝 p, ∀ i x, FiniteAt z (fun w => L w i x)
  identity : ∀ᶠ z in 𝓝 p, ∀ i x, D z i (L z i x) + L z i (D z i x) = x-(if i=c then x else 0)

variable (F : Family p A D c)
def factors (z : V) (i : I) : M →+ M := (F.L z i).toAddMonoidHom

theorem regular :
    ∀ᶠ z in 𝓝 p, ∀ i (f : V → M), FiniteAt z f →
      FiniteAt z (fun w => factors F w i (f w)) := by
  filter_upwards [F.regular] with z h i f e
  exact FiniteAt.apply (F:=fun w => factors F w i) e
    (fun w => map_smul (F.L w i)) (h i)

def evaluate (c : I) : (I →₀ M) →+ M :=
  (FunLike.evalLinearMap ℂ (I →₀ M) c).toAddMonoidHom

def atProduct (c : I) : (I → M) →+ M :=
  ⟨⟨fun x => x c,rfl⟩,fun _ _ => rfl⟩

def extend (c : I) : M →+ (I → M) where
  toFun x i := if i=c then x else 0
  map_zero' := by funext i;split <;> rfl
  map_add' x y := by funext i;rw [Pi.add_apply];split <;> simp

omit [Module ℂ M] in
theorem atExtend (c i : I) (x : M) : extend c x i=if i=c then x else 0 := rfl

theorem scale (c : I) (r : ℂ) (x : M) : extend c (r • x)=r • extend c x := by
  funext i
  rw [atExtend,Pi.smul_apply,atExtend]
  split
  · rfl
  rw [smul_zero]

end
end KSActiveLabel