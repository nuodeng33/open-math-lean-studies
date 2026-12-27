import BReflection.TenthGSecondActual
import BReflection.TenthGTableAll
import BReflection.Mod31CoeffReduction
import BReflection.TenthGRowsCoefficients
namespace MultiplicationBudget.BReflection.TenthG
noncomputable section
open Polynomial IsLocalRing
open MultiplicationBudget.BReflection.Ninth (oddIdx evalTerms)
set_option maxHeartbeats 6000000
theorem actual_prepared_pending {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (W : IsDedekindDomain.HeightOneSpectrum S)
    [CharP (ResidueField (W.valuation K).valuationSubring) 31]
    (Q : Fin 10→K) (e : Fin 5) (d : Fin 3) (dir : Bool) (δ : K)
    (hdir : dir=decide (e.val≠0)) (hδ : δ≠0) (hδs : dir=true→ W.valuation K δ<1)
    (h6 : Q 6=0) (h9 : Q 9=0) (hq : ∀ j,evalTerms (terms j) Q=0)
    (hodd : ∀ i : Fin 3,W.valuation K (Q (oddIdx i)/(if dir then δ else 1))≤1)
    (hpre : ∀ i : Fin 3,i<d→ W.valuation K (Q (oddIdx i)/(if dir then δ else 1))<1)
    (hodd1 : Q (oddIdx d)/(if dir then δ else 1)=1)
    (heven : ∀ i : Fin 4,W.valuation K (Q (evenIdx i))≤1)
    (heven1 : ∀ i : Fin 4,e.val=i.val+1→ Q (evenIdx i)=1) :
    ∃ v : Fin 10→ResidueField (W.valuation K).valuationSubring,
      TableCuts v 0 0 false ∧ ∀ j,evalTerms (chartTerms (tableMode 0 false) j) v=0 := by
  classical
  let V:=W.valuation K
  let R:=V.valuationSubring
  let r:=residue R
  obtain ⟨m,hm,z,ho,he,hc,hc0,hz6,hz9,hz⟩:=actual_prepare_chart V Q dir δ hδ hδs hodd heven h6 h9 hq
  let v : Fin 10→ResidueField R:=r ∘ z
  have hmode : tableMode e m.cp=m := by
    cases m with | mk a c =>
      change a=dir at hm
      simp only [tableMode,←hdir,hm]
  have hcut : TableCuts v e d m.cp := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change r (z (oddIdx d))=1
      have h1 : z (oddIdx d)=1:=Subtype.ext ((ho d).trans hodd1)
      rw [h1,map_one]
    · intro i hi; change r (z (oddIdx i))=0
      apply (residue_eq_zero_iff _).mpr
      apply (Valuation.mem_maximalIdeal_iff K V).mpr
      rw [ho i]; exact hpre i hi
    · intro i hi; change r (z (evenIdx i))=1
      have h1 : z (evenIdx i)=1:=Subtype.ext ((he i).trans (heven1 i hi))
      rw [h1,map_one]
    · intro h; change r (z 7)=0; rw [hc0 h,map_zero]
    · change r (z 6)=0; rw [hz6,map_zero]
    · change r (z 9)=0; rw [hz9,map_zero]
  have hz' : ∀ j,evalTerms (chartTerms (tableMode e m.cp) j) v=0 := by simpa only [hmode] using hz
  rcases tenthg_table_all v e d m.cp hcut hz' with hp|hp
  · rcases hp with ⟨hE,hD,hC⟩
    exact ⟨v,by simpa only [hE,hD,hC] using hcut,by simpa only [hE,hC] using hz'⟩
  · exfalso
    rcases hp with ⟨hE,hD,hC,hpin⟩
    have ht : dir=true := by rw [hdir,hE]; decide
    have ho' : ∀ i : Fin 3,(z (oddIdx i):K)=Q (oddIdx i)/δ := by intro i; simpa only [ht,ite_true] using ho i
    have ha : Q 0/δ=1 := by simpa [hD,ht,oddIdx] using hodd1
    have hr : Q 3=1 := heven1 2 (by rw [hE]; decide)
    exact actual_g030_second W Q z δ hδ (hδs ht) ho' he (hc hC) ha hr h6 h9 hpin hq
#print axioms actual_prepared_pending
theorem actual_normalized_pending {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (W : IsDedekindDomain.HeightOneSpectrum S)
    [CharP (ResidueField (W.valuation K).valuationSubring) 31]
    (Q : Fin 10→K) (k : Fin 7) (hA : Q 0≠0) (h6 : Q 6=0) (h9 : Q 9=0) (hq : ∀ j,evalTerms (terms j) Q=0)
    (hb : ∀ i : Fin 7,W.valuation K (Q (boundedIdx i))≤1)
    (ha : Q (boundedIdx k)=1) (hpr : ∀ i : Fin 7,i<k→ W.valuation K (Q (boundedIdx i))<1) :
    ∃ v : Fin 10→ResidueField (W.valuation K).valuationSubring,
      TableCuts v 0 0 false ∧ ∀ j,evalTerms (chartTerms (tableMode 0 false) j) v=0 := by
  let V:=W.valuation K
  let oi (i : Fin 3) : Fin 7:=⟨i.val,by omega⟩
  let ei (i : Fin 4) : Fin 7:=⟨i.val+3,by omega⟩
  have hOb (i : Fin 3) : boundedIdx (oi i)=oddIdx i := by fin_cases i <;> rfl
  have hEb (i : Fin 4) : boundedIdx (ei i)=evenIdx i := by fin_cases i <;> rfl
  have hib (i : Fin 3) : V (Q (oddIdx i))≤1 := by rw [←hOb i]; exact hb (oi i)
  have heb (i : Fin 4) : V (Q (evenIdx i))≤1 := by rw [←hEb i]; exact hb (ei i)
  by_cases hk : k.val<3
  · let d : Fin 3:=⟨k.val,hk⟩
    have hdk : oi d=k:=Fin.ext rfl
    have hod : Q (oddIdx d)=1 := by rw [←hOb d,hdk]; exact ha
    have hp (i : Fin 3) (hi : i<d) : V (Q (oddIdx i))<1 := by
      rw [←hOb i]; apply hpr; change i.val<k.val; exact hi
    exact actual_prepared_pending W Q 0 d false 1 (by decide) one_ne_zero (by intro h; cases h) h6 h9 hq
      (by intro i; simpa only [Bool.false_eq_true,ite_false,div_one] using hib i)
      (by intro i hi; simpa only [Bool.false_eq_true,ite_false,div_one] using hp i hi)
      (by simpa only [Bool.false_eq_true,ite_false,div_one] using hod) heb (by intro i hi; omega)
  · let e : Fin 5:=⟨k.val-2,by omega⟩
    have he0 : e.val≠0 := by dsimp [e]; omega
    have hes (i : Fin 3) : V (Q (oddIdx i))<1 := by rw [←hOb i]; apply hpr; change i.val<k.val; omega
    have he1 (i : Fin 4) (hi : e.val=i.val+1) : Q (evenIdx i)=1 := by
      rw [←hEb i]
      have hik : ei i=k := by apply Fin.ext; change i.val+3=k.val; dsimp [e] at hi; omega
      rw [hik]; exact ha
    obtain ⟨d,δ,hδ,hδs,hodd,hodd1,hpres⟩:=Ninth.actual_odd_direction V Q hA hes
    exact actual_prepared_pending W Q e d true δ (by simp [he0]) hδ (fun _=>hδs) h6 h9 hq
      (by simpa only [ite_true] using hodd) (by simpa only [ite_true] using hpres)
      (by simpa only [ite_true] using hodd1) heb he1
#print axioms actual_normalized_pending
theorem actual_free_tenthg_pending {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Algebra ℤ S]
    [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) [v.asIdeal.LiesOver prime31Ideal]
    (w : BRowBridge.RowInput K) (ha : w.a≠0) (hb : w.b=0) (hf : w.f=0) (hg : w.g≠0)
    (hrows : ∀ j,BRowBridge.rows (X^32) w j=0) :
    ∃ p : K[X], ∃ hp : Irreducible p,
      letI : Fact (Irreducible p):=⟨hp⟩
      letI : FiniteDimensional K (AdjoinRoot p):=(AdjoinRoot.powerBasis hp.ne_zero).finite
      letI : IsDedekindDomain (integralClosure S (AdjoinRoot p)):=integralClosure.isDedekindDomain S K _
      letI : IsFractionRing (integralClosure S (AdjoinRoot p)) (AdjoinRoot p):=IsIntegralClosure.isFractionRing_of_finite_extension S K _ _
      ∃ W : IsDedekindDomain.HeightOneSpectrum (integralClosure S (AdjoinRoot p)),
        let V:=W.valuation (AdjoinRoot p)
        W.asIdeal.LiesOver v.asIdeal ∧ (v.valuation K).HasExtension V ∧ CharP (ResidueField V.valuationSubring) 31 ∧
        ∃ z : Fin 10→ResidueField V.valuationSubring,
          TableCuts z 0 0 false ∧ ∀ j,evalTerms (chartTerms (tableMode 0 false) j) z=0 := by
  classical
  let : CharP (ResidueField (v.valuation K).valuationSubring) 31 := charP_of_injective_ringHom (mod31ToAdicResidue (L:=K) v).injective 31
  let input : Input K:=⟨w.a,w.d,w.g,w.x,w.t,w.u,w.c,w.s,w.r/w.g⟩
  have hsource : source input=w := by
    cases w
    simp [source,input,hg,←mul_div_assoc]
    exact ⟨hb.symm,hf.symm⟩
  have hbase : ∀ j,nrows (scaled input) j=0 := actual_tenthg_rows_zero input hg (by simpa only [hsource] using hrows)
  let x : Fin 10→K:=(scaled input).vec
  have hx : ∀ j,evalTerms (terms j) x=0 := by
    intro j; change evalTerms (terms j) (scaled input).vec=0; rw [terms_eval,hbase j,mul_zero]
  obtain ⟨k,p,hp,W,hV,hW,Q,hA,hQ6,hQ9,hQ,hbQ,haQ,hprior⟩:=actual_physical_normalization v x ha rfl rfl hx
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : CharZero L:=⟨fun m n h=>Nat.cast_injective (R:=K) ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
  let : FiniteDimensional K L:=(AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L):=integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  let V:=W.valuation L
  let : (v.valuation K).HasExtension V:=hV
  let hc31 : CharP (ResidueField V.valuationSubring) 31 := charP_of_injective_ringHom (algebraMap (ResidueField (v.valuation K).valuationSubring) (ResidueField V.valuationSubring)).injective 31
  let : CharP (ResidueField V.valuationSubring) 31 := hc31
  obtain ⟨z,hC,hz⟩:=actual_normalized_pending W Q k hA hQ6 hQ9 hQ hbQ haQ hprior
  exact ⟨p,hp,W,hW,hV,hc31,z,hC,hz⟩
#print axioms actual_free_tenthg_pending
end
end MultiplicationBudget.BReflection.TenthG
