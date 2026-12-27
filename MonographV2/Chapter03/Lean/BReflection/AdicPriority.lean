import BReflection.WeightedPriority
import BReflection.AdicRootExtension
namespace MultiplicationBudget.BReflection
open Polynomial IsDedekindDomain.HeightOneSpectrum
noncomputable section
theorem adic_exists_finite_place {S K L : Type*} [CommRing S] [IsDedekindDomain S]
    [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra S L] [IsScalarTower S K L]
    (v : IsDedekindDomain.HeightOneSpectrum S) :
    letI : IsDedekindDomain (integralClosure S L) := integralClosure.isDedekindDomain S K L
    letI : IsFractionRing (integralClosure S L) L := IsIntegralClosure.isFractionRing_of_finite_extension S K L _
    ∃ w : IsDedekindDomain.HeightOneSpectrum (integralClosure S L), w.asIdeal.LiesOver v.asIdeal ∧ (v.valuation K).HasExtension (w.valuation L) := by
  classical
  let B:=integralClosure S L
  let : IsDedekindDomain B:=integralClosure.isDedekindDomain S K L
  let : Module.Finite S B:=IsIntegralClosure.finite S K L B
  let : IsFractionRing B L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L B
  let : Module.IsTorsionFree S L:=by
    rw [Module.isTorsionFree_iff_algebraMap_injective,IsScalarTower.algebraMap_eq S K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective S K)
  let : Module.IsTorsionFree S B:=IsIntegralClosure.isTorsionFree S L
  let q : v.asIdeal.primesOver B:=Classical.choice (show Nonempty (v.asIdeal.primesOver B) by infer_instance)
  let w : IsDedekindDomain.HeightOneSpectrum B:=⟨q.val,inferInstance,Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  let : w.asIdeal.LiesOver v.asIdeal:=q.property.2
  have he : 0<w.asIdeal.ramificationIdx S:=Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  refine ⟨w,q.property.2,⟨?_⟩⟩
  intro x y
  change v.valuation K x≤v.valuation K y ↔ w.valuation L (algebraMap K L x)≤w.valuation L (algebraMap K L y)
  rw [←valuation_liesOver L v w x,←valuation_liesOver L v w y]
  exact (pow_le_pow_iff_left₀ zero_le zero_le he.ne').symm
#print axioms adic_exists_finite_place
theorem weighted_adic_priority_exists {ι S K : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) (w : ι→ℕ) (hw : ∀ i,0<w i) (x : ι→K) (hn : ∃ i,x i≠0) :
    ∃ k, x k≠0 ∧ ∃ q : K[X], ∃ hq : Irreducible q,
      letI : Fact (Irreducible q) := ⟨hq⟩
      letI : FiniteDimensional K (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
      letI : IsDedekindDomain (integralClosure S (AdjoinRoot q)) := integralClosure.isDedekindDomain S K _
      letI : IsFractionRing (integralClosure S (AdjoinRoot q)) (AdjoinRoot q) := IsIntegralClosure.isFractionRing_of_finite_extension S K _ _
      ∃ W : IsDedekindDomain.HeightOneSpectrum (integralClosure S (AdjoinRoot q)),
        let V:=W.valuation (AdjoinRoot q)
        (v.valuation K).HasExtension V ∧ W.asIdeal.LiesOver v.asIdeal ∧
        (AdjoinRoot.root q)^(w k)=algebraMap K (AdjoinRoot q) (x k) ∧ AdjoinRoot.root q≠0 ∧
        ((∀ i,v.valuation K (x i)<1)→ V (AdjoinRoot.root q)<1) ∧
        ∃ z : ι→V.valuationSubring,
          (∀ i,algebraMap K (AdjoinRoot q) (x i)=(AdjoinRoot.root q)^(w i)*(z i:AdjoinRoot q)) ∧ z k=1 ∧
          (∀ i,i<k→ V (z i:AdjoinRoot q)<1) := by
  classical
  obtain ⟨k,hvk,hmax,hprior⟩:=positive_weight_max_first w hw (fun i=>v.valuation K (x i)) (by obtain ⟨i,hi⟩:=hn; exact ⟨i,(map_ne_zero (v.valuation K)).mpr hi⟩)
  have hk : x k≠0 := (map_ne_zero (v.valuation K)).mp hvk
  obtain ⟨q,hqi,hroot⟩:=exists_adjoinRoot_power (x k) (w k) (hw k).ne'
  let : Fact (Irreducible q):=⟨hqi⟩
  let L:=AdjoinRoot q
  let : FiniteDimensional K L:=(AdjoinRoot.powerBasis hqi.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L):=integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  obtain ⟨W,hW,hV⟩:=adic_exists_finite_place (K:=K) (L:=L) v
  let V:=W.valuation L
  let : (v.valuation K).HasExtension V:=hV
  have hkL : algebraMap K L (x k)≠0 := fun h=>hk ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have hρ0 : AdjoinRoot.root q≠0 := by intro h; rw [h,zero_pow (hw k).ne'] at hroot; exact hkL hroot.symm
  have hCmp (i : ι) : V (algebraMap K L (x i))^(w k)≤V (algebraMap K L (x k))^(w i) := by
    have h := (Valuation.HasExtension.val_map_le_iff (v.valuation K) V (x i^(w k)) (x k^(w i))).mpr (by simpa only [map_pow] using hmax i)
    simpa only [map_pow] using h
  obtain ⟨z,hz,hzk⟩:=weighted_normalize_from_root V w hw (fun i=>algebraMap K L (x i)) k (AdjoinRoot.root q) hroot hkL hCmp
  refine ⟨k,hk,q,hqi,W,hV,hW,hroot,hρ0,?_,z,hz,hzk,?_⟩
  · intro hsmall
    have h := (Valuation.HasExtension.val_map_lt_one_iff (v.valuation K) V (x k)).mpr (hsmall k)
    rw [←hroot,map_pow] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (hw k).ne').mp (by simpa only [one_pow] using h)
  · intro i hi
    have hlt : V (algebraMap K L (x i))^(w k)<V (algebraMap K L (x k))^(w i) := by
      have h := (Valuation.HasExtension.val_map_lt_iff (v.valuation K) V (x i^(w k)) (x k^(w i))).mpr (by simpa only [map_pow] using hprior i hi)
      simpa only [map_pow] using h
    have hlt' : V (algebraMap K L (x i))<(V (AdjoinRoot.root q))^(w i) := by
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (hw k).ne').mp
      rw [←hroot,map_pow] at hlt
      simpa only [←pow_mul,Nat.mul_comm] using hlt
    rw [hz i,map_mul,map_pow] at hlt'
    exact (mul_lt_iff_lt_one_right (pow_pos (pos_of_ne_zero ((map_ne_zero V).mpr hρ0)) _)).mp hlt'
#print axioms weighted_adic_priority_exists
end
end MultiplicationBudget.BReflection
