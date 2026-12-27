import BReflection.TenthGSecondAxisPlace
import BReflection.TenthGPrepare
import Mathlib.Algebra.CharP.Algebra
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
open Polynomial IsLocalRing
open MultiplicationBudget.BReflection.Ninth (oddIdx evalTerms evalTerms_map)
set_option maxHeartbeats 3000000
theorem actual_g030_second {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (W : IsDedekindDomain.HeightOneSpectrum S)
    [CharP (ResidueField (W.valuation K).valuationSubring) 31]
    (Q : Fin 10→K) (z : Fin 10→(W.valuation K).valuationSubring) (δ : K) (hδ : δ≠0)
    (hδs : W.valuation K δ<1) (ho : ∀ i : Fin 3,(z (oddIdx i):K)=Q (oddIdx i)/δ)
    (he : ∀ i : Fin 4,(z (evenIdx i):K)=Q (evenIdx i)) (hc : (z 7:K)=Q 7)
    (ha : Q 0/δ=1) (hr : Q 3=1) (h6 : Q 6=0) (h9 : Q 9=0)
    (hpin : ∀ i : Fin 10,i≠0→ i≠3→ residue _ (z i)=0)
    (hq : ∀ j,evalTerms (terms j) Q=0) : False := by
  let V:=W.valuation K
  have hA : Q 0=δ := by simpa using (div_eq_iff hδ).mp ha
  have hA0 : Q 0≠0 := by rw [hA]; exact hδ
  let a : Fin 10→K:=![Q 0,Q 1,Q 2/Q 0,0,Q 4,Q 5,0,Q 7,Q 8/Q 0,0]
  have hvec : axisVec a=Q := by funext i; fin_cases i <;> simp [axisVec,a,hA0,hr,h6,h9]
  have az : ∀ j,axisEval j a=0 := axis_all_zero a hA0 (by simpa only [hvec] using hq)
  have hsmall (i : Fin 10) (h0 : i≠0) (h3 : i≠3) : V (z i:K)<1 :=
    (Valuation.mem_maximalIdeal_iff K V).mp ((residue_eq_zero_iff (z i)).mp (hpin i h0 h3))
  have asmall (i : Fin 10) : V (a i)<1 := by
    fin_cases i
    · change V (Q 0)<1; rwa [hA]
    · change V (Q 1)<1; rw [←show (z 1:K)=Q 1 from he 0]; exact hsmall 1 (by decide) (by decide)
    · change V (Q 2/Q 0)<1; rw [hA,←show (z 2:K)=Q 2/δ from ho 1]; exact hsmall 2 (by decide) (by decide)
    · change V 0<1; rw [map_zero]; exact zero_lt_one
    · change V (Q 4)<1; rw [←show (z 4:K)=Q 4 from he 1]; exact hsmall 4 (by decide) (by decide)
    · change V (Q 5)<1; rw [←show (z 5:K)=Q 5 from he 3]; exact hsmall 5 (by decide) (by decide)
    · change V 0<1; rw [map_zero]; exact zero_lt_one
    · change V (Q 7)<1; rw [←hc]; exact hsmall 7 (by decide) (by decide)
    · change V (Q 8/Q 0)<1; rw [hA,←show (z 8:K)=Q 8/δ from ho 2]; exact hsmall 8 (by decide) (by decide)
    · change V 0<1; rw [map_zero]; exact zero_lt_one
  obtain ⟨k,hk,p,hp,U,hUV,hroot,hρ,hρs,b,hb,hbk⟩:=weighted_adic_normalization_exists W axisWeight
    (by intro i; fin_cases i <;> decide) a ⟨0,hA0⟩
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : (W.valuation K).HasExtension U:=hUV
  let : CharP (ResidueField U.valuationSubring) 31 := charP_of_injective_ringHom
    (algebraMap (ResidueField (W.valuation K).valuationSubring) (ResidueField U.valuationSubring)).injective 31
  have az' (j : Fin 9) : axisEval j (fun i=>algebraMap K L (a i))=0 := by
    have h:=congrArg (algebraMap K L) (az j)
    change algebraMap K L (evalTerms (axisTerms j) a)=_ at h
    rw [evalTerms_map,map_zero] at h; exact h
  have hi : ∀ j,axisInit j (residue U.valuationSubring ∘ b)=0 := fun j=>axis_weighted_initial U (AdjoinRoot.root p) hρ (hρs asmall) _ b hb az' j
  have hk3 : k≠3 := by intro h; apply hk; rw [h]; rfl
  have hk6 : k≠6 := by intro h; apply hk; rw [h]; rfl
  have hk9 : k≠9 := by intro h; apply hk; rw [h]; rfl
  have hbad:=axis_initial_active_zero (residue U.valuationSubring ∘ b) hi k hk3 hk6 hk9
  simp [hbk] at hbad
#print axioms actual_g030_second
end
end MultiplicationBudget.BReflection.TenthG
