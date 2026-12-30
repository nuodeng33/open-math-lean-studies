import KSFullLiftBezoutChart

namespace KSConeRows
open Filter Topology KSLocalMove KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M I : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {A : Weight M} {D : V → I → M →+ M}

structure Family (p : V) (A : Weight M) (D : V → I → M →+ M) where
  L : V → I → Module.End ℂ M
  grade : ∀ z i n x, x ∈ A n → L z i x ∈ A (n+(-1))
  regular : ∀ᶠ z in 𝓝 p, ∀ i x, FiniteAt z (fun w => L w i x)
  identity : ∀ᶠ z in 𝓝 p, ∀ i x, D z i (L z i x) + L z i (D z i x) = x

variable (F : Family p A D)

def factors (z : V) (i : I) : M →+ M := (F.L z i).toAddMonoidHom

theorem regular :
    ∀ᶠ z in 𝓝 p, ∀ i (f : V → M), FiniteAt z f →
      FiniteAt z (fun w => factors F w i (f w)) := by
  filter_upwards [F.regular] with z h i f e
  exact FiniteAt.apply (F:=fun w => factors F w i) e
    (fun w => map_smul (F.L w i)) (h i)

include F in
theorem product : contracts p (each I M) (KSLevel.product (fun _ => A))
    (fun z => KSLane.product (D z)) := by
  refine ⟨fun z => KSLane.product (factors F z),⟨?_,?_⟩,?_⟩
  · intro z r x
    exact funext fun i => map_smul (F.L z i) r (x i)
  · intro n f q
    filter_upwards [q,regular F] with z h t
    exact ⟨fun i => F.grade z i n _ (h.1 i),fun i => t i _ (h.2 i)⟩
  filter_upwards [F.identity] with z s x
  exact funext fun i => s i (x i)

end
end KSConeRows