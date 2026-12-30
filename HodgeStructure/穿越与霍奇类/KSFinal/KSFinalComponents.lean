import KSFinalTensor

open scoped TensorProduct
open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}

variable {n : ℕ}

theorem exterior_finite (b : Module.Basis (Fin (n+1)) K M) (a : ExteriorAlgebra K M) :
    (∑ j : Fin (n+2), (ExteriorAlgebra.toExteriorPower K M j.val a).val) = a := by
  induction a using DirectSum.Decomposition.inductionOn fun i => ⋀[K]^i M with
  | zero => simp
  | add x y hx hy => simp only [map_add,Submodule.coe_add, Finset.sum_add_distrib,hx,hy]
  | @homogeneous j x =>
    by_cases h : j < n+2
    · rw [Finset.sum_eq_single_of_mem (⟨j,h⟩ : Fin (n+2)) (Finset.mem_univ _) (by
        intro k _ hk
        have hne : j ≠ k.val := fun e => hk (Fin.ext e.symm)
        rw [ExteriorAlgebra.toExteriorPower_coe_of_ne K M hne,Submodule.coe_zero])]
      rw [ExteriorAlgebra.toExteriorPower_coe]
    · let := exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq j
        (by rw [Nat.card_fin]; omega)
      rw [Subsingleton.elim x 0]
      simp

namespace Frame
variable (B : Frame Q n) [Invertible (2 : K)]

abbrev Index (n : ℕ) := Finset (Fin n) × Fin (n+2)

/-- A tensor block associated with a degree and a right word. -/
def down (p : Index n) : Module.End K (even Q) →ₗ[K] TensorPower K p.2.val M :=
  (altSection K M p.2.val).comp (B.piece p.1 p.2.val)

def up (p : Index n) : TensorPower K p.2.val M →ₗ[K] Module.End K (even Q) :=
  B.encode.comp ((LinearMap.single K (fun _ => ExteriorAlgebra K M) p.1).comp
    ((ExteriorAlgebra.exteriorPower K p.2.val M).subtype.comp (wedgeQuotient K M p.2.val)))

theorem down_transport (p : Index n) (g : spinGroup Q) :
    (B.down p).comp (spinConj g) =
      (onPower (spinAction g).toLinearMap p.2.val).comp (B.down p) := by
  apply LinearMap.ext
  intro x
  simp only [down,LinearMap.comp_apply,piece_transport,altSection_natural]

theorem up_transport (p : Index n) (g : spinGroup Q) :
    (B.up p).comp (onPower (spinAction g).toLinearMap p.2.val) =
      (spinConj g).comp (B.up p) := by
  apply LinearMap.ext
  intro x
  have h := DFunLike.congr_fun (wedge_natural (spinAction g).toLinearMap p.2.val) x
  rw [LinearMap.comp_apply,LinearMap.comp_apply] at h
  simp only [up, LinearMap.comp_apply,h,Submodule.subtype_apply,LinearMap.single_apply,
    ← encode_transport]
  apply congrArg B.encode
  funext s
  rw [LinearMap.compLeft_apply]
  simp only [Pi.single_apply,Function.comp_apply]
  split
  · exact exteriorPower.coe_map _ _
  · exact (map_zero (spinAlt g)).symm

theorem up_down [CharZero K] (p : Index n) (T : Module.End K (even Q)) :
    B.up p (B.down p T) =
      B.encode (Pi.single p.1 (B.piece p.1 p.2.val T).val) := by
  simp only [up,down,LinearMap.comp_apply,wedge_altSection,LinearMap.single_apply,
    Submodule.subtype_apply]

theorem sum_up_down [CharZero K] (T : Module.End K (even Q)) :
    (∑ p : Index n, B.up p (B.down p T)) = T := by
  simp only [up_down,piece_val,← map_sum]
  have hr : ∀ T : Module.End K (even Q),
      (∑ p : Index n, Pi.single p.1
      (ExteriorAlgebra.toExteriorPower K M p.2.val (B.decode T p.1)).val) = B.decode T := by
    intro S
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ s, Pi.single s (B.decode S s) := by
        apply Finset.sum_congr rfl
        intro s _
        exact (map_sum (LinearMap.single K (fun _ => ExteriorAlgebra K M) s)
          (fun j : Fin (n+2) => (ExteriorAlgebra.toExteriorPower K M j.val (B.decode S s)).val)
          Finset.univ).symm.trans (by rw [exterior_finite B.b]; rfl)
      _ = _ := LinearMap.sum_single_apply (fun _ => ExteriorAlgebra K M) (B.decode S)
  rw [hr,encode_decode]

theorem all_blocks [CharZero K] :
    (∑ p : Index n, (B.up p).comp (B.down p)) = LinearMap.id := by
  apply LinearMap.ext
  intro T
  rw [LinearMap.sum_apply]
  exact B.sum_up_down T

end Frame
end
end KSFinal
