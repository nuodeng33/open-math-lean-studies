import SecondPoleLinkPeakDirectionPhysical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
theorem normalize_main {S K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (v : IsDedekindDomain.HeightOneSpectrum S)
    (x : Fin 11→K) (live : x 7≠0 ∨ x 8≠0 ∨ x 9≠0)
    (heq : ∀ j,evalTerms (polys j) x=0)
    (hc : CharP (ResidueField (v.valuation K).valuationSubring) 31)
    (h3 : ¬IsSquare (3:ResidueField (v.valuation K).valuationSubring))
    (h6 : ¬IsSquare (6:ResidueField (v.valuation K).valuationSubring))
    (hd : ¬IsSquare (-231:ResidueField (v.valuation K).valuationSubring)) : Place := by
  classical
  obtain ⟨k,_,p,hp,W,hV,_,_,hρ,_,u,hu,huk,hprior⟩ :=
    weighted_adic_priority_exists v bandWeights (by intro i;fin_cases i <;> decide)
      (band 1 x) ⟨0,one_ne_zero⟩
  let _ : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let _ : FiniteDimensional K L := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let _ : IsDedekindDomain (integralClosure S L) := integralClosure.isDedekindDomain S K L
  let _ : IsFractionRing (integralClosure S L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  let V := W.valuation L
  let ρ := AdjoinRoot.root p
  let Q : Fin 11→L := fun i=>algebraMap K L (x i)/ρ^(wt i)
  have nz : ρ≠0 := hρ
  have hs (i : Fin 11) : algebraMap K L (x i)=ρ^(wt i)*Q i := by
    dsimp [Q]
    field_simp [nz]
  have hb (i : Fin 6) : algebraMap K L (band 1 x i)=ρ^(bandWeights i)*band ρ⁻¹ Q i := by
    fin_cases i
    · change algebraMap K L 1=ρ^1*ρ⁻¹
      rw [map_one,pow_one,mul_inv_cancel₀ nz]
    · exact hs 2
    · exact hs 5
    · exact hs 0
    · exact hs 1
    exact hs 3
  have hQ (i : Fin 6) : band ρ⁻¹ Q i=(u i:L) :=
    mul_left_cancel₀ (pow_ne_zero _ nz) ((hb i).symm.trans (hu i))
  have heq' (j : Fin 11) : evalTerms (polys j) (fun i=>algebraMap K L (x i))=0 := by
    have e := congrArg (algebraMap K L) (heq j)
    rw [Balanced.evalTerms_map,map_zero] at e
    exact e
  have hQeq (j : Fin 11) : liftRow ρ⁻¹ 1 Q j=0 := by
    have e := physical_scale nz _ Q hs j
    rw [heq' j] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ nz)
  let _ : (v.valuation K).HasExtension V := hV
  let _ : CharP (ResidueField (v.valuation K).valuationSubring) 31 := hc
  let _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hchar : CharP (ResidueField V.valuationSubring) 31 :=
    charP_of_injective_ringHom (algebraMap (ResidueField (v.valuation K).valuationSubring)
      (ResidueField V.valuationSubring)).injective 31
  have qne (i : Fin 11) (hi : x i≠0) : Q i≠0 :=
    div_ne_zero ((map_ne_zero_iff _ (algebraMap K L).injective).mpr hi) (pow_ne_zero _ nz)
  refine .atRoot V hchar ρ⁻¹ Q k ⟨inv_ne_zero nz,?_,hQeq,?_,?_,?_,
    tests_lift (v.valuation K) V x Q nz hs h3 h6 hd⟩
  · exact live.imp (qne _) (Or.imp (qne _) (qne _))
  · intro i
    rw [hQ]
    exact (u i).property
  · rw [hQ,huk]
    rfl
  intro i hi
  rw [hQ]
  exact hprior i hi

#print axioms normalize_main

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
