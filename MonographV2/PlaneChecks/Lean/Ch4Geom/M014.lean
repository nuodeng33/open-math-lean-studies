module
public import Ch4Geom.M013

-- Source BGeneralSeamActual
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem genSeamV_mem (p : PrefixParams) (ρ s x τ : ℝ) (v : Fin 3→ℝ)
    (u : Fin 5→ℝ) (w : Fin 4→ℝ) {q : ℝ[X]} (hq : q∈V_sub p) :
    polyToE32 q∈Submodule.span ℝ (Set.range (genSeamBasis p ρ s x τ v u w)) := by
  unfold V_sub at hq
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨i,rfl⟩ := hq
    exact Submodule.subset_span ⟨Fin.castLE (by decide) i,by fin_cases i <;> rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb

theorem genSeamU_mem (p : PrefixParams) (u : Fin 5→ℝ) : genSeamU p u∈V_sub p := by
  have h (i : Fin 6) : vBasis p i∈V_sub p := Submodule.subset_span ⟨i,rfl⟩
  unfold genSeamU eplusPoly
  simp only [←smul_eq_C_mul]
  change (u 4) • vBasis p 5+(u 3) • vBasis p 4+
    (((u 2) • vBasis p 3+(u 1) • vBasis p 2)+(u 0) • vBasis p 1)∈V_sub p
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h 5)) (Submodule.smul_mem _ _ (h 4)))
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h 3)) (Submodule.smul_mem _ _ (h 2))) (Submodule.smul_mem _ _ (h 1)))

theorem genSeamWplusT_mem (p : PrefixParams) (w : Fin 4→ℝ) : T_drop p+genSeamW p w∈V_sub p := by
  have h (i : Fin 6) : vBasis p i∈V_sub p := Submodule.subset_span ⟨i,rfl⟩
  unfold genSeamW eplusPoly
  simp only [←smul_eq_C_mul]
  change vBasis p 5+((w 3) • vBasis p 4+
    (((w 2) • vBasis p 3+(w 1) • vBasis p 2)+(w 0) • vBasis p 1))∈V_sub p
  exact Submodule.add_mem _ (h 5) (Submodule.add_mem _ (Submodule.smul_mem _ _ (h 4))
    (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (h 3)) (Submodule.smul_mem _ _ (h 2))) (Submodule.smul_mem _ _ (h 1))))

/-- The entire original centered seam parameterization is realized by
finite original B programs at τ≠0. The constant adjustment in the
sixth product is exactly in V; it is not an additional gate. -/
theorem genSeamProj_actual (p : PrefixParams) (hD : p.D0_drop≠0)
    (ρ s x τ : ℝ) (hτ : τ≠0) (v : Fin 3→ℝ) (u : Fin 5→ℝ) (w : Fin 4→ℝ) :
    genSeamProj p ρ s x τ v u w∈ActualSpacesB := by
  let M := genSeamM p ρ s x τ v
  let Mlit := M_B_poly p ρ (C (1/τ)*L0_drop p+eplusPoly 0 s x) (genSeamL p τ v)
  let q := Mlit-M
  have hq : q∈V_sub p := genSeamM_literal_diff p hD ρ s x τ hτ v
  have hU : genSeamU p u-q∈V_sub p := Submodule.sub_mem _ (genSeamU_mem p u) hq
  have hpref : normPrefixPoly6 .product20 (genBPrefix p)=V_sub p := by
    rw [centered_normPrefix_eq _ _ (genBPrefix_centered p),genBPrefix_inverse p hD]
  rw [←hpref,normPrefixPoly6_eq_span] at hU
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hU
  let a := genSeamFiniteNorm p ρ s x τ v w c
  let G := genSeamBasis p ρ s x τ v u w
  let S := Submodule.span ℝ (Set.range G)
  let N := Submodule.span ℝ (Set.range (normBasis25 .product20 a))
  have hG (i : Fin 8) : G i∈S := Submodule.subset_span ⟨i,rfl⟩
  have hN : N≤S := by
    rw [Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    by_cases hj : j.val<6
    · let i : Fin 6 := ⟨j.val,hj⟩
      have hi : Fin.castLE (by decide : 6≤8) i=j := Fin.ext rfl
      have he : normPolyBasis25 .product20 a j=normBasis6 .product20 (genBPrefix p) i := by
        rw [←hi,←normBasis6_agrees,genSeamFinite_prefix_basis]
      unfold normBasis25
      rw [he]
      apply genSeamV_mem
      rw [←hpref,normPrefixPoly6_eq_span]
      exact Submodule.subset_span ⟨i,rfl⟩
    · have he : j=6∨j=7 := by
        rcases (show j.val=6∨j.val=7 by omega) with h|h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases he with rfl|rfl
      · unfold normBasis25
        rw [genSeamFinite_fifth p hD]
        change polyToE32 Mlit∈S
        have hm : Mlit=M+q := by unfold q; abel
        rw [hm,map_add]
        exact Submodule.add_mem _ (hG 6) (genSeamV_mem p ρ s x τ v u w hq)
      · unfold normBasis25
        rw [genSeamFinite_sixth p hD,hc]
        have hZ : (Mlit+(genSeamU p u-q)-C (c 0))*(T_drop p+genSeamW p w)=
            genSeamZ p ρ s x τ v u w-C (c 0)*(T_drop p+genSeamW p w) := by
          unfold q M; unfold genSeamZ; ring
        change polyToE32 ((Mlit+(genSeamU p u-q)-C (c 0))*(T_drop p+genSeamW p w))∈S
        rw [hZ,map_sub,←smul_eq_C_mul,map_smul]
        exact Submodule.sub_mem _ (hG 7) (Submodule.smul_mem _ _ (genSeamV_mem p ρ s x τ v u w (genSeamWplusT_mem p w)))
  have hSrank : Module.finrank ℝ S=8 := by rw [finrank_span_eq_card (genSeamBasis_independent p ρ s x τ v u w),Fintype.card_fin]
  have hNrank : Module.finrank ℝ N=8 := by rw [finrank_span_eq_card (linearIndependent_normBasis25 .product20 a),Fintype.card_fin]
  have hEq : N=S := Submodule.eq_of_le_of_finrank_le hN (by rw [hNrank,hSrank])
  have hproj : genSeamProj p ρ s x τ v u w=normProj25 .product20 a := by
    unfold genSeamProj normProj25
    rw [←projOfSubspace8_eq_of_basis (genSeamBasis_independent p ρ s x τ v u w) rfl,
      ←projOfSubspace8_eq_of_basis (linearIndependent_normBasis25 .product20 a) rfl]
    exact congrArg projOfSubspace8 hEq.symm
  rw [hproj,←orderedBOfNorm25_reparam a 0,←orderedBProj_norm]
  exact orderedBProj_mem_ActualSpacesB _

#print axioms genSeamProj_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
