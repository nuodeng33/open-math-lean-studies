module

public import O5Canonical
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-! Unitarization without choosing a special basis: the averaged Hermitian
Gram matrix intertwines the inverse and the adjoint at every group element.
The dual of a simple representation supplies the actual conjugate character. -/
open CategoryTheory Finset
open scoped Matrix ComplexOrder
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

private theorem posSemidef_sum {J n : Type} [Fintype n] (s : Finset J)
    (A : J → Matrix n n ℂ) (h : ∀ j ∈ s, (A j).PosSemidef) :
    (∑ j ∈ s, A j).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Matrix.PosSemidef.zero
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem character_inv_eq_star (V : FDRep ℂ G) (g : G) :
    V.character g⁻¹ = star (V.character g) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let P := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
  let H := ∑ j : G, (P j)ᴴ * P j
  have Hpos : H.PosDef := by
    have hs := posSemidef_sum ((Finset.univ : Finset G).erase 1)
      (fun j => (P j)ᴴ * P j) (fun j _ => Matrix.posSemidef_conjTranspose_mul_self (P j))
    unfold H
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1:G))]
    simp only [map_one,Matrix.conjTranspose_one,mul_one]
    exact Matrix.PosDef.one.add_posSemidef hs
  have hU : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt Hpos.det_pos)
  have hInv : (P g)ᴴ * H * P g = H := by
    calc
      _ = ∑ j : G, (P (j*g))ᴴ * P (j*g) := by
        simp only [H,Finset.mul_sum,Finset.sum_mul,map_mul,Matrix.conjTranspose_mul,mul_assoc]
      _ = _ := Fintype.sum_bijective (·*g) (Group.mulRight_bijective g) _ _ fun _ => rfl
  have h1 : P g * P g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have h2 : (P g)ᴴ * H = H * P g⁻¹ := by
    simpa only [mul_assoc,h1,mul_one] using congrArg (· * P g⁻¹) hInv
  have h3 : (P g)ᴴ = H * P g⁻¹ * H⁻¹ := by
    simpa only [mul_assoc,Matrix.mul_nonsing_inv H hU,mul_one] using congrArg (· * H⁻¹) h2
  have hT (a : G) : V.character a = (P a).trace := by
    change LinearMap.trace ℂ V (V.ρ a) = (LinearMap.toMatrix b b (V.ρ a)).trace
    exact LinearMap.trace_eq_matrix_trace ℂ b _
  rw [hT,hT,← Matrix.trace_conjTranspose,h3,Matrix.trace_mul_comm _ (H⁻¹),← mul_assoc,
    Matrix.nonsing_inv_mul H hU,one_mul]

theorem conjugate_mem [DecidableEq G] {χ : G → ℂ} (hχ : χ ∈ chars G) :
    star χ ∈ chars G := by
  obtain ⟨⟨V,hV,rfl⟩,hn⟩ := (chars_iff G χ).mp hχ
  let W := FDRep.of (Representation.dual V.ρ)
  have hW : W.character = star V.character := by
    funext g
    exact (V.char_dual g).trans (character_inv_eq_star V g)
  have hp : charPair W.character W.character = 1 := by
    have he := charpair_characters V V
    rw [if_pos rfl] at he
    rw [← he]
    unfold charPair
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    simp only [W,FDRep.char_dual,inv_inv,mul_comm]
  refine (chars_iff G _).mpr ⟨⟨W,norm_one_simple W hp,hW⟩,?_⟩
  intro he
  apply hn
  simpa using congrArg star he

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.character_inv_eq_star
#print axioms MAIS.O5Regular.conjugate_mem
