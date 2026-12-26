module
public import BReflection.WeightedValuationScale
public import BGeneralQuarter.OddPole
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
@[expose] public section
namespace MultiplicationBudget.BReflection
open Polynomial IsDedekindDomain.HeightOneSpectrum
noncomputable section

theorem exists_adjoinRoot_power {K : Type*} [Field K] (a : K) (n : ℕ) (hn : n≠0) :
    ∃ q : K[X], Irreducible q ∧ (AdjoinRoot.root q)^n=algebraMap K (AdjoinRoot q) a := by
  let p : K[X]:=X^n-C a
  have hd : p.natDegree=n:=natDegree_X_pow_sub_C a
  have h0 : p≠0 := by intro h; rw [h,natDegree_zero] at hd; exact hn hd.symm
  have hu : ¬IsUnit p:=not_isUnit_of_natDegree_pos p (hd.symm ▸ Nat.pos_of_ne_zero hn)
  obtain ⟨q,hqi,hqd⟩:=WfDvdMonoid.exists_irreducible_factor hu h0
  refine ⟨q,hqi,?_⟩
  have h : Polynomial.aeval (AdjoinRoot.root q) p=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]; exact hqd
  simpa only [p,map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero] using h

theorem adic_exists_finite_extension {S K L : Type*} [CommRing S] [IsDedekindDomain S]
    [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra S L] [IsScalarTower S K L]
    (v : IsDedekindDomain.HeightOneSpectrum S) :
    ∃ V : Valuation L (WithZero (Multiplicative ℤ)), (v.valuation K).HasExtension V := by
  classical
  let B:=integralClosure S L
  let : IsDedekindDomain B := integralClosure.isDedekindDomain S K L
  let : Module.Finite S B := IsIntegralClosure.finite S K L B
  let : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension S K L B
  let : Module.IsTorsionFree S L := by
    rw [Module.isTorsionFree_iff_algebraMap_injective,IsScalarTower.algebraMap_eq S K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective S K)
  let : Module.IsTorsionFree S B := IsIntegralClosure.isTorsionFree S L
  let q : v.asIdeal.primesOver B := Classical.choice (show Nonempty (v.asIdeal.primesOver B) by infer_instance)
  let w : IsDedekindDomain.HeightOneSpectrum B:=⟨q.val,inferInstance,Ideal.ne_bot_of_mem_primesOver v.ne_bot q.property⟩
  let : w.asIdeal.LiesOver v.asIdeal := q.property.2
  have he : 0<w.asIdeal.ramificationIdx S:=Ideal.ramificationIdx_pos_of_isDedekindDomain' w.asIdeal v.ne_bot
  refine ⟨w.valuation L,⟨?_⟩⟩
  intro x y
  change v.valuation K x≤v.valuation K y ↔ w.valuation L (algebraMap K L x)≤w.valuation L (algebraMap K L y)
  rw [←valuation_liesOver L v w x,←valuation_liesOver L v w y]
  exact (pow_le_pow_iff_left₀ zero_le zero_le he.ne').symm
theorem weighted_adic_normalization_exists {ι S K : Type*} [Fintype ι]
    [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) (w : ι→ℕ) (hw : ∀ i,0<w i)
    (x : ι→K) (hn : ∃ i,x i≠0) :
    ∃ k, x k≠0 ∧ ∃ q : K[X], ∃ hq : Irreducible q,
      letI : Fact (Irreducible q) := ⟨hq⟩
      ∃ V : Valuation (AdjoinRoot q) (WithZero (Multiplicative ℤ)),
        (v.valuation K).HasExtension V ∧
        (AdjoinRoot.root q)^(w k)=algebraMap K (AdjoinRoot q) (x k) ∧
        AdjoinRoot.root q≠0 ∧
        ((∀ i,v.valuation K (x i)<1) → V (AdjoinRoot.root q)<1) ∧
        ∃ z : ι→V.valuationSubring,
          (∀ i,algebraMap K (AdjoinRoot q) (x i)=(AdjoinRoot.root q)^(w i)*(z i:AdjoinRoot q)) ∧ z k=1 := by
  classical
  obtain ⟨k,hvk,hmax⟩:=positive_weight_max w hw (fun i=>v.valuation K (x i)) (by
    obtain ⟨i,hi⟩:=hn
    exact ⟨i,(map_ne_zero (v.valuation K)).mpr hi⟩)
  have hk : x k≠0 := (map_ne_zero (v.valuation K)).mp hvk
  obtain ⟨q,hqi,hroot⟩:=exists_adjoinRoot_power (x k) (w k) (hw k).ne'
  let : Fact (Irreducible q):=⟨hqi⟩
  let L:=AdjoinRoot q
  let : FiniteDimensional K L := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  obtain ⟨V,hV⟩:=adic_exists_finite_extension (K:=K) (L:=L) v
  let : (v.valuation K).HasExtension V:=hV
  have hkL : algebraMap K L (x k)≠0 := fun h=>hk ((algebraMap K L).injective (h.trans (map_zero _).symm))
  have hρ0 : AdjoinRoot.root q≠0 := by
    intro h; rw [h,zero_pow (hw k).ne'] at hroot; exact hkL hroot.symm
  have hCmp (i : ι) : V (algebraMap K L (x i))^(w k)≤V (algebraMap K L (x k))^(w i) := by
    have h := (Valuation.HasExtension.val_map_le_iff (v.valuation K) V (x i^(w k)) (x k^(w i))).mpr (by simpa only [map_pow] using hmax i)
    simpa only [map_pow] using h
  obtain ⟨z,hz,hzk⟩:=weighted_normalize_from_root V w hw (fun i=>algebraMap K L (x i)) k (AdjoinRoot.root q) hroot hkL hCmp
  refine ⟨k,hk,q,hqi,V,hV,hroot,hρ0,?_,z,hz,hzk⟩
  intro hsmall
  have h := (Valuation.HasExtension.val_map_lt_one_iff (v.valuation K) V (x k)).mpr (hsmall k)
  rw [←hroot,map_pow] at h
  exact (pow_lt_pow_iff_left₀ zero_le zero_le (hw k).ne').mp (by simpa only [one_pow] using h)
#print axioms weighted_adic_normalization_exists
#print axioms exists_adjoinRoot_power
#print axioms adic_exists_finite_extension
end
end MultiplicationBudget.BReflection
