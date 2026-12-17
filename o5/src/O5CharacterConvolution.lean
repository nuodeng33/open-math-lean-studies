module

public import O5ActualProjection

@[expose] public section

/-! The actual character convolution projection. This uses a central Schur
average, not the unformalized choice of a unitary basis and matrix
coefficient orthogonality. -/
open CategoryTheory Finset
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Group G] [Fintype G]

def centralCharacter (V : FDRep ℂ G) : Module.End ℂ V :=
  ∑ g, V.character g⁻¹ • V.ρ g

theorem centralCharacter_comm (V : FDRep ℂ G) (a : G) :
    centralCharacter V * V.ρ a = V.ρ a * centralCharacter V := by
  unfold centralCharacter
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,← map_mul]
  refine Fintype.sum_equiv (MulAut.conj a⁻¹).toEquiv _ _ fun g => ?_
  change V.character g⁻¹ • V.ρ (g*a) =
    V.character (a⁻¹*g*(a⁻¹)⁻¹)⁻¹ • V.ρ (a*(a⁻¹*g*(a⁻¹)⁻¹))
  have hInv : (a⁻¹*g*(a⁻¹)⁻¹)⁻¹ = a⁻¹*g⁻¹*(a⁻¹)⁻¹ := by group
  have he : a*(a⁻¹*g*(a⁻¹)⁻¹) = g*a := by group
  rw [hInv,V.char_conj,he]

theorem centralCharacter_scalar (V : FDRep ℂ G) [Simple V] :
    centralCharacter V = ((Fintype.card G : ℂ)/(Module.finrank ℂ V : ℂ)) • 1 := by
  classical
  let A := centralCharacter V
  let f : V ⟶ V :=
    ⟨FGModuleCat.ofHom A, fun a => FGModuleCat.hom_ext (centralCharacter_comm V a)⟩
  have hdHom : Module.finrank ℂ (V ⟶ V) = 1 := by
    rw [FDRep.finrank_hom_simple_simple,if_pos ⟨Iso.refl V⟩]
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' (K:=ℂ)
    (𝟙 V) (CategoryTheory.id_nonzero V)).mp hdHom f
  have hA : A = c • 1 := (congrArg (fun p : V ⟶ V => p.hom.hom.hom) hc).symm
  have hTr : LinearMap.trace ℂ V A = (Fintype.card G : ℂ) := by
    have hP := charpair_characters V V
    rw [if_pos rfl] at hP
    have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have he := (inv_mul_eq_iff_eq_mul₀ hg).mp hP
    simp only [mul_one] at he
    unfold A centralCharacter
    simpa only [map_sum,map_smul,FDRep.character,smul_eq_mul,mul_comm]
      using he
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (simple_rank_pos V).ne'
  have hh : c = (Fintype.card G : ℂ)/(Module.finrank ℂ V : ℂ) := by
    rw [hA,map_smul,LinearMap.trace_one,smul_eq_mul] at hTr
    exact (eq_div_iff hd).mpr hTr
  simpa only [hh] using hA

theorem character_convolution_square (V : FDRep ℂ G) [Simple V] (g : G) :
    (∑ x, V.character (g*x⁻¹) * V.character x) =
      (Fintype.card G : ℂ) / (Module.finrank ℂ V : ℂ) * V.character g := by
  have hSum : (∑ x, V.character x • V.ρ x⁻¹) = centralCharacter V :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun x => by simp
  calc
    _ = LinearMap.trace ℂ V (V.ρ g * centralCharacter V) := by
      rw [← hSum,Finset.mul_sum,map_sum]
      simp only [mul_smul_comm,map_smul,← map_mul,FDRep.character,smul_eq_mul,mul_comm]
    _ = _ := by
      rw [centralCharacter_scalar,mul_smul_comm,mul_one,map_smul,smul_eq_mul,FDRep.character]

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.character_convolution_square
