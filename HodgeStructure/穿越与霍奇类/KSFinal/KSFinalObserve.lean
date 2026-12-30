import KSFinalSpin

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


def leftAction (g : spinGroup Q) : Module.End K (even Q) :=
  (Algebra.lmul K (even Q)) ⟨g.val, spinGroup.mem_even g.property⟩

theorem leftAction_apply (g : spinGroup Q) (z : even Q) :
    (leftAction g z).val = g.val * z.val := rfl

variable [Invertible (2 : K)]

/-- Every exterior power has a realization in the endomorphisms of the even Clifford
    regular module. The right letter only corrects parity, and is held fixed. -/
def observe (Q : QuadraticForm K M) (u : M) (j : ℕ) :
    (⋀[K]^j M) →ₗ[K] Module.End K (even Q) :=
  LinearMap.mk₂ K
    (fun a z => ⟨embedAlt Q j a * z.val * rightLetter Q u j, even_output u j a z⟩)
    (fun a b z => Subtype.ext (by
      change embedAlt Q j (a+b) * z.val * rightLetter Q u j =
        embedAlt Q j a * z.val * rightLetter Q u j + embedAlt Q j b * z.val * rightLetter Q u j
      rw [map_add,add_mul,add_mul]))
    (fun c a z => Subtype.ext (by
      change embedAlt Q j (c • a) * z.val * rightLetter Q u j =
        c • (embedAlt Q j a * z.val * rightLetter Q u j)
      rw [map_smul,smul_mul_assoc,smul_mul_assoc]))
    (fun a z w => Subtype.ext (by
      change embedAlt Q j a * (z.val+w.val) * rightLetter Q u j =
        embedAlt Q j a * z.val * rightLetter Q u j + embedAlt Q j a * w.val * rightLetter Q u j
      rw [mul_add,add_mul]))
    (fun c a z => Subtype.ext (by
      change embedAlt Q j a * (c • z.val) * rightLetter Q u j =
        c • (embedAlt Q j a * z.val * rightLetter Q u j)
      rw [mul_smul_comm,smul_mul_assoc]))

theorem observe_val (Q : QuadraticForm K M) (u : M) (j : ℕ)
    (a : ⋀[K]^j M) (z : even Q) :
    (observe Q u j a z).val = embedAlt Q j a * z.val * rightLetter Q u j := rfl

theorem observe_eval (Q : QuadraticForm K M) (u : M) (j : ℕ) (a : ⋀[K]^j M) :
    (observe Q u j a 1).val = (equivExterior Q).symm a.val * rightLetter Q u j := by
  rw [observe_val]
  change embedAlt Q j a * 1 * _ = _
  rw [mul_one]
  rfl

theorem observe_injective (u : M) (hu : Q u ≠ 0) (j : ℕ) :
    Function.Injective (observe Q u j) := by
  intro a b h
  have t := congrArg (fun f : Module.End K (even Q) => (f 1).val) h
  rw [observe_eval,observe_eval] at t
  exact Subtype.ext ((equivExterior Q).symm.injective (rightLetter_inj u hu j t))

theorem observe_transport (g : spinGroup Q) (u : M) (j : ℕ) (a : ⋀[K]^j M) (z : even Q) :
    observe Q u j (exteriorPower.map j (spinAction g).toLinearMap a) (leftAction g z) =
       leftAction g (observe Q u j a z) := by
  apply Subtype.ext
  rw [observe_val, leftAction_apply, leftAction_apply, observe_val, alt_spinAction]
  simp only [mul_assoc]
  rw [← mul_assoc (g⁻¹).val, show (g⁻¹).val * g.val = 1 from spinGroup.coe_star_mul_self g,
    one_mul]

omit [Invertible (2 : K)] in
theorem leftAction_inv (g : spinGroup Q) (z : even Q) :
    leftAction g (leftAction g⁻¹ z) = z := by
  apply Subtype.ext
  rw [leftAction_apply, leftAction_apply, ← mul_assoc,
      show g.val * (g⁻¹).val = 1 from spinGroup.coe_mul_star_self g, one_mul]

theorem fixed_iff_commutes (g : spinGroup Q) (u : M) (hu : Q u ≠ 0)
    (j : ℕ) (a : ⋀[K]^j M) :
    exteriorPower.map j (spinAction g).toLinearMap a = a ↔
      ∀ z, observe Q u j a (leftAction g z) = leftAction g (observe Q u j a z) := by
  constructor
  · intro h z
    simpa only [h] using observe_transport g u j a z
  · intro h
    apply observe_injective u hu
    apply LinearMap.ext
    intro z
    have t := (observe_transport g u j a (leftAction g⁻¹ z)).trans (h (leftAction g⁻¹ z)).symm
    rw [leftAction_inv] at t
    exact t

theorem all_fixed_iff (G : Set (spinGroup Q)) (u : M) (hu : Q u ≠ 0)
    (j : ℕ) (a : ⋀[K]^j M) :
    (∀ g ∈ G, exteriorPower.map j (spinAction g).toLinearMap a = a) ↔
      ∀ g ∈ G, ∀ z, observe Q u j a (leftAction g z) = leftAction g (observe Q u j a z) := by
  simp_rw [fixed_iff_commutes _ u hu]

end
end KSFinal
