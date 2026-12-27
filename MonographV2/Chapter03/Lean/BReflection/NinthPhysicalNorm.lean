import BReflection.AdicPriority
import BReflection.NinthTermsEval
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
open Polynomial
def boundedIdx : Fin 8→Fin 10 := ![0,2,8,1,4,3,5,9]
def oddIdx : Fin 3→Fin 10 := ![0,2,8]
def evenIdx : Fin 5→Fin 10 := ![1,4,3,5,9]
theorem nrows_zero_map {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L] (f : K→+*L)
    (x : Fin 10→K) (hx : ∀ j,nrows (Scaled.ofVec x) j=0) : ∀ j,nrows (Scaled.ofVec (f ∘ x)) j=0 := by
  intro j
  have ht := ninthTerms_eval (Scaled.ofVec x) j
  rw [Scaled.vec_ofVec,hx j,mul_zero] at ht
  have hm := congrArg f ht
  rw [evalTerms_map,map_zero] at hm
  have hn := ninthTerms_eval (Scaled.ofVec (f ∘ x)) j
  rw [Scaled.vec_ofVec,hm] at hn
  exact (mul_eq_zero.mp hn.symm).resolve_left (by norm_num)
theorem actual_physical_normalization {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (v : IsDedekindDomain.HeightOneSpectrum S) (x : Fin 10→K)
    (hH : x 0≠0) (heq : ∀ j,nrows (Scaled.ofVec x) j=0) :
    ∃ k : Fin 8, ∃ p : K[X], ∃ hp : Irreducible p,
      letI : Fact (Irreducible p):=⟨hp⟩
      letI : FiniteDimensional K (AdjoinRoot p):=(AdjoinRoot.powerBasis hp.ne_zero).finite
      letI : IsDedekindDomain (integralClosure S (AdjoinRoot p)):=integralClosure.isDedekindDomain S K _
      letI : IsFractionRing (integralClosure S (AdjoinRoot p)) (AdjoinRoot p):=IsIntegralClosure.isFractionRing_of_finite_extension S K _ _
      ∃ W : IsDedekindDomain.HeightOneSpectrum (integralClosure S (AdjoinRoot p)),
        let V:=W.valuation (AdjoinRoot p)
        (v.valuation K).HasExtension V ∧ W.asIdeal.LiesOver v.asIdeal ∧
        ∃ Q : Fin 10→AdjoinRoot p,
          Q 0≠0 ∧ (∀ j,nrows (Scaled.ofVec Q) j=0) ∧
          (∀ i : Fin 8,V (Q (boundedIdx i))≤1) ∧ Q (boundedIdx k)=1 ∧
          ∀ i : Fin 8,i<k→ V (Q (boundedIdx i))<1 := by
  classical
  obtain ⟨k,hk,p,hp,W,hV,hW,hroot,hρ,_,z,hz,hzk,hprior⟩:=weighted_adic_priority_exists v (wt ∘ boundedIdx)
    (by intro i; fin_cases i <;> decide) (x ∘ boundedIdx) ⟨0,by simpa [boundedIdx] using hH⟩
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : CharZero L := ⟨fun m n h => Nat.cast_injective (R:=K) ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
  let : FiniteDimensional K L:=(AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L):=integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  let V:=W.valuation L
  let ρ:=AdjoinRoot.root p
  let Q : Fin 10→L:=fun i=>algebraMap K L (x i)/ρ^(wt i)
  have hscale (i : Fin 10) : algebraMap K L (x i)=ρ^(wt i)*Q i := by dsimp [Q]; field_simp [ρ,hρ]
  have hQ (i : Fin 8) : Q (boundedIdx i)=(z i:L) := by
    dsimp [Q]; rw [show algebraMap K L (x (boundedIdx i))=ρ^(wt (boundedIdx i))*(z i:L) from hz i]
    field_simp [ρ,hρ]
  have heq' : ∀ j,nrows (Scaled.ofVec (fun i=>algebraMap K L (x i))) j=0 := nrows_zero_map (algebraMap K L) x heq
  refine ⟨k,p,hp,W,hV,hW,Q,?_,ninth_physical_normalize_zero ρ hρ _ Q hscale heq',?_,?_,?_⟩
  · apply div_ne_zero _ (pow_ne_zero _ hρ)
    exact fun h=>hH ((algebraMap K L).injective (h.trans (map_zero _).symm))
  · intro i; rw [hQ]; exact (z i).property
  · rw [hQ,hzk]; rfl
  · intro i hi; rw [hQ]; exact hprior i hi
theorem actual_odd_direction {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (V : Valuation K Γ)
    (Q : Fin 10→K) (hH : Q 0≠0) (hsmall : ∀ i : Fin 3,V (Q (oddIdx i))<1) :
    ∃ d : Fin 3, ∃ δ : K, δ≠0 ∧ V δ<1 ∧
      (∀ i : Fin 3,V (Q (oddIdx i)/δ)≤1) ∧ Q (oddIdx d)/δ=1 ∧
      ∀ i : Fin 3,i<d→ V (Q (oddIdx i)/δ)<1 := by
  obtain ⟨d,hd,hmax,hfirst⟩:=positive_weight_max_first (fun _ : Fin 3=>1) (by simp) (fun i=>V (Q (oddIdx i)))
    ⟨0,(map_ne_zero V).mpr (by simpa [oddIdx] using hH)⟩
  let δ:=Q (oddIdx d)
  have hδ : δ≠0 := (map_ne_zero V).mp hd
  have hval : 0<V δ := pos_of_ne_zero hd
  refine ⟨d,δ,hδ,hsmall d,?_,div_self hδ,?_⟩
  · intro i; rw [V.map_div,div_le_one₀ hval]; simpa only [pow_one] using hmax i
  · intro i hi; rw [V.map_div,div_lt_one₀ hval]; simpa only [pow_one] using hfirst i hi
#print axioms actual_physical_normalization
#print axioms actual_odd_direction
end
end MultiplicationBudget.BReflection.Ninth
