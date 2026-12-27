import BReflection.NinthChartPrepare
import BReflection.NinthRFPlace
import Mathlib.Algebra.CharP.Algebra
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
open Polynomial IsLocalRing
theorem actual_rf00_input {K : Type} {Γ : Type*} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ)
    (Q : Fin 10→K) (z : Fin 10→V.valuationSubring) (δ : K) (hδ : δ≠0) (hδs : V δ<1)
    (ho : ∀ i : Fin 3,(z (oddIdx i):K)=Q (oddIdx i)/δ)
    (he : ∀ i : Fin 5,(z (evenIdx i):K)=Q (evenIdx i))
    (hu : (z 6:K)=Q 6) (hc : (z 7:K)=Q 7)
    (hf : Q 2/δ=1) (hr : Q 9=1)
    (hz : ∀ i : Fin 10,i≠2→ i≠9→ residue V.valuationSubring (z i)=0)
    (hq : ∀ j,nrows (Scaled.ofVec Q) j=0) :
    ∃ a : Fin 9→K, a 2≠0 ∧ (∀ i,V (a i)<1) ∧ (∀ j,nrows (Scaled.ofVec (rfVec a)) j=0) := by
  have hF : Q 2=δ := by simpa using (div_eq_iff hδ).mp hf
  let a : Fin 9→K:=![Q 0/Q 2,Q 1,Q 2,Q 3,Q 4,Q 5,Q 6,Q 7,Q 8/Q 2]
  have hF0 : Q 2≠0 := by rw [hF]; exact hδ
  have hvec : rfVec a=Q := by
    funext i; fin_cases i <;> simp [rfVec,a,hF0,hr]
  have hsmall (i : Fin 10) (h2 : i≠2) (h9 : i≠9) : V (z i:K)<1 :=
    (Valuation.mem_maximalIdeal_iff K V).mp ((residue_eq_zero_iff (z i)).mp (hz i h2 h9))
  refine ⟨a,hF0,?_,by rw [hvec]; exact hq⟩
  intro i; fin_cases i
  · change V (Q 0/Q 2)<1; rw [hF,←show (z 0:K)=Q 0/δ from ho 0]; exact hsmall 0 (by decide) (by decide)
  · change V (Q 1)<1; rw [←show (z 1:K)=Q 1 from he 0]; exact hsmall 1 (by decide) (by decide)
  · change V (Q 2)<1; rwa [hF]
  · change V (Q 3)<1; rw [←show (z 3:K)=Q 3 from he 2]; exact hsmall 3 (by decide) (by decide)
  · change V (Q 4)<1; rw [←show (z 4:K)=Q 4 from he 1]; exact hsmall 4 (by decide) (by decide)
  · change V (Q 5)<1; rw [←show (z 5:K)=Q 5 from he 3]; exact hsmall 5 (by decide) (by decide)
  · change V (Q 6)<1; rw [←hu]; exact hsmall 6 (by decide) (by decide)
  · change V (Q 7)<1; rw [←hc]; exact hsmall 7 (by decide) (by decide)
  · change V (Q 8/Q 2)<1; rw [hF,←show (z 8:K)=Q 8/δ from ho 2]; exact hsmall 8 (by decide) (by decide)
#print axioms actual_rf00_input
theorem actual_rf_second_place {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (W : IsDedekindDomain.HeightOneSpectrum S)
    [CharP (ResidueField (W.valuation K).valuationSubring) 31]
    (a : Fin 9→K) (hf : a 2≠0) (hsmall : ∀ i,W.valuation K (a i)<1)
    (ha : ∀ j,nrows (Scaled.ofVec (rfVec a)) j=0) : False := by
  obtain ⟨k,hk,p,hp,V,hV,hroot,hρ,hρs,z,hz,hzk⟩:=weighted_adic_normalization_exists W rfWeight
    (by intro i; fin_cases i <;> decide) a ⟨2,hf⟩
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : CharZero L := ⟨fun m n h => Nat.cast_injective (R:=K) ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
  let : (W.valuation K).HasExtension V:=hV
  let m := algebraMap K L
  let : CharP (ResidueField V.valuationSubring) 31 := charP_of_injective_ringHom
    (algebraMap (ResidueField (W.valuation K).valuationSubring) (ResidueField V.valuationSubring)).injective 31
  have hf' : m (a 2)≠0 := fun h=>hf (m.injective (h.trans (map_zero _).symm))
  have hmap : ∀ j,nrows (Scaled.ofVec (rfVec (m ∘ a))) j=0 := by
    have h := nrows_zero_map m (rfVec a) ha
    have hm : m ∘ rfVec a = rfVec (m ∘ a) := by funext i; fin_cases i <;> simp [rfVec,Function.comp_apply,map_mul,map_one]
    rw [hm] at h
    exact h
  exact rf_second_normalization_impossible V (AdjoinRoot.root p) hρ (hρs hsmall) (m ∘ a) z hz hf' hmap k hzk
#print axioms actual_rf_second_place
end
end MultiplicationBudget.BReflection.Ninth
