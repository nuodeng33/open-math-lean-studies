import KSFullRegularTerms

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

variable {u : V → M}

theorem FiniteAt.pre {ρ : V → V} (r : ContDiff ℂ ω ρ)
    (h : FiniteAt (ρ p) u) : FiniteAt p (u ∘ ρ) := by
  induction h with
  | constant x => exact FiniteAt.constant x
  | add _ _ a b => exact a.add b
  | scale v _ a => exact FiniteAt.scale (germ.pre r v) a
  | equal _ e a => exact a.equal (e.comp_tendsto r.continuous.continuousAt)

theorem FiniteAt.apply {F : V → M →+ N}
    (h : FiniteAt p u) (s : ∀ z (a : ℂ) x, F z (a • x)=a • F z x)
    (t : ∀ x, FiniteAt p (fun z => F z x)) :
    FiniteAt p (fun z => F z (u z)) := by
  induction h with
  | constant x => exact t x
  | add _ _ a b =>
    simp only [Pi.add_apply,map_add]
    exact a.add b
  | scale v _ a =>
    simp only [s]
    exact FiniteAt.scale v a
  | equal _ e a =>
    refine a.equal ?_
    filter_upwards [e] with z q
    rw [q]

theorem FiniteAt.linear (h : FiniteAt p u) (F : M →ₗ[ℂ] N) :
    FiniteAt p (fun z => F (u z)) :=
  h.apply (F:=fun _ => F.toAddMonoidHom) (fun _ => map_smul F) (fun _ => .constant _)

theorem scalarIff {f : V → ℂ} : FiniteAt p f ↔ germ p f := by
  constructor
  · intro h
    induction h with
    | constant x => exact scalar x
    | add _ _ a b => exact a.add b
    | scale v _ a => exact v.mul a
    | equal _ e a => exact a.congr e
  intro h
  simpa only [smul_eq_mul,mul_one] using FiniteAt.scale h (FiniteAt.constant (1:ℂ))

end
end KSRegular