module

public import O5SL2Degree

@[expose] public section

/-! Connect the arithmetically verified lower bound to the actual
nontrivial irreducible-character catalog, not an arbitrary probe list. -/
open CategoryTheory
open scoped MatrixGroups
namespace MAIS.O5SL2
noncomputable section

theorem nontrivial_character_has_nontrivial_action {G : Type} [Group G] [Fintype G]
    (V : FDRep ℂ G) [Simple V] (hn : V.character ≠ 1) :
    ¬∀ g, V.ρ g = 1 := by
  intro h
  let d := Module.finrank ℂ V
  have hC (g : G) : V.character g = (d:ℂ) := by
    change LinearMap.trace ℂ V (V.ρ g) = (d:ℂ)
    rw [h g,LinearMap.trace_one]
  have hP := MAIS.O5Regular.charpair_characters V V
  rw [if_pos rfl] at hP
  simp only [MAIS.O5Regular.charPair,hC,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_assoc] at hP
  have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hg,one_mul] at hP
  have hp : d*d=1 := by exact_mod_cast hP
  have hd : d=1 := Nat.dvd_one.mp ⟨d,hp.symm⟩
  apply hn
  funext g
  simp [hC,hd]

theorem irreducible_degree_SL2_F512 [Fintype (SL(2,F512))]
    (V : FDRep ℂ (SL(2,F512))) [Simple V] (hn : V.character ≠ 1) :
    511 ≤ Module.finrank ℂ V :=
  degree_SL2_F512 V (nontrivial_character_has_nontrivial_action V hn)

open MAIS.O5Regular in
theorem catalog_degree_SL2_F512 [Fintype (SL(2,F512))] [DecidableEq (SL(2,F512))]
    (i : Species (SL(2,F512))) : 511 ≤ dim (SL(2,F512)) i.val := by
  obtain ⟨⟨V,hV,hC⟩,hne⟩ := (chars_iff _ _).mp i.2
  letI := hV
  rw [dim_correct _ i.2 V hV hC]
  exact irreducible_degree_SL2_F512 V (by rw [hC]; exact hne)

end
end MAIS.O5SL2
#print axioms MAIS.O5SL2.catalog_degree_SL2_F512
