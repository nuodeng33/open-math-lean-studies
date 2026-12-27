import BReflection.NinthRowsCoefficients
import BReflection.NinthRFActual
import BReflection.NinthTableAll
import BReflection.NinthExceptionalTwo
import BReflection.Mod31CoeffReduction
namespace MultiplicationBudget.BReflection.Ninth
noncomputable section
open Polynomial IsLocalRing
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
theorem actual_prepared_pending {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (W : IsDedekindDomain.HeightOneSpectrum S)
    [CharP (ResidueField (W.valuation K).valuationSubring) 31]
    (Q : Fin 10→K) (e : Fin 6) (d : Fin 3) (dir : Bool) (δ : K)
    (hdir : dir=decide (e.val≠0)) (hδ : δ≠0) (hδs : dir=true→ W.valuation K δ<1)
    (hH : Q 0≠0) (hq : ∀ j,nrows (Scaled.ofVec Q) j=0)
    (hodd : ∀ i : Fin 3,W.valuation K (Q (oddIdx i)/(if dir then δ else 1))≤1)
    (hpre : ∀ i : Fin 3,i<d→ W.valuation K (Q (oddIdx i)/(if dir then δ else 1))<1)
    (hodd1 : Q (oddIdx d)/(if dir then δ else 1)=1)
    (heven : ∀ i : Fin 5,W.valuation K (Q (evenIdx i))≤1)
    (heven1 : ∀ i : Fin 5,e.val=i.val+1→ Q (evenIdx i)=1) :
    ∃ v : Fin 10→ResidueField (W.valuation K).valuationSubring,
      TablePending e 0 false false ∧ TableCuts v e 0 false false ∧
      ∀ j,evalTerms (chartTerms (tableMode e false false) j) v=0 := by
  classical
  let V:=W.valuation K
  let R:=V.valuationSubring
  let r:=residue R
  obtain ⟨m,hm,z,ho,he,hu,hc,hu0,hc0,hz⟩:=actual_prepare_chart V Q dir δ hδ hδs hodd heven hq
  let v : Fin 10→ResidueField R := r ∘ z
  have hmode : tableMode e m.up m.cp=m := by
    cases m with | mk a u c =>
      change a=dir at hm
      change dir=decide (e.val≠0) at hdir
      simp only [tableMode,←hdir,hm]
  have hcut : TableCuts v e d m.up m.cp := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · change r (z (oddIdx d))=1
      have h1 : z (oddIdx d)=1 := Subtype.ext ((ho d).trans hodd1)
      rw [h1,map_one]
    · intro i hi
      change r (z (oddIdx i))=0
      apply (residue_eq_zero_iff _).mpr
      apply (Valuation.mem_maximalIdeal_iff K V).mpr
      rw [ho i]; exact hpre i hi
    · intro i hi
      change r (z (evenIdx i))=1
      have h1 : z (evenIdx i)=1 := Subtype.ext ((he i).trans (heven1 i hi))
      rw [h1,map_one]
    · intro h; change r (z 6)=0; rw [hu0 h,map_zero]
    · intro h; change r (z 7)=0; rw [hc0 h,map_zero]
  have hz' : ∀ j,evalTerms (chartTerms (tableMode e m.up m.cp) j) v=0 := by simpa only [hmode] using hz
  rcases ninth_table_all v e d m.up m.cp hcut hz' with hp|hp
  · rcases hp with ⟨hp,hd,huF,hcF⟩
    refine ⟨v,⟨hp,rfl,rfl,rfl⟩,?_,?_⟩
    · simpa only [hd,huF,hcF] using hcut
    · simpa only [huF,hcF] using hz'
  · exfalso
    rcases hp with ⟨hE,hD,hU,hC,hpin⟩ | ⟨hE,hD,hU,hC,hpin⟩ | ⟨hE,hD,hU,hC,hpin⟩
    · have ht : dir=true := by rw [hdir,hE]; decide
      have ho' : ∀ i : Fin 3,(z (oddIdx i):K)=Q (oddIdx i)/δ := by intro i; simpa only [ht,ite_true] using ho i
      have hf : Q 2/δ=1 := by simpa [hD,ht,oddIdx] using hodd1
      have hr : Q 9=1 := heven1 4 (by rw [hE]; decide)
      obtain ⟨a,haf,has,ha⟩:=actual_rf00_input V Q z δ hδ (hδs ht) ho' he (hu hU) (hc hC) hf hr hpin hq
      exact actual_rf_second_place W a haf has ha
    · have ht : dir=true := by rw [hdir,hE]; decide
      have hmul (i : Fin 3) : Q (oddIdx i)=δ*(z (oddIdx i):K) := by
        have hi : (z (oddIdx i):K)=Q (oddIdx i)/δ := by simpa only [ht,ite_true] using ho i
        rw [hi]
        field_simp [hδ]
      have rx : r (z 4)=1 := hcut.2.2.1 1 (by rw [hE]; decide)
      have rs : r (z 8)=1 := by
        have h := hcut.1
        change r (z (tableOdd d))=1 at h
        rw [hD] at h
        exact h
      exact xs10_actual_exclude V (Scaled.ofVec Q) (Scaled.ofVec z) δ hδ
        (hmul 0) (hmul 1) (hmul 2) (he 0).symm (he 2).symm (he 1).symm
        (hq 0) (hq 1) (hq 3)
        (hpin 0 (by decide) (by decide)) (hpin 2 (by decide) (by decide))
        (hpin 1 (by decide) (by decide)) (hpin 3 (by decide) (by decide)) rx rs
    · have rv : r (z 3)=1 := hcut.2.2.1 2 (by rw [hE]; decide)
      exact vs00_actual_exclude V (Scaled.ofVec Q) (Scaled.ofVec z) hH
        (he 0).symm (he 2).symm (he 1).symm (hu hU).symm
        (hq 0) (hq 1) (hq 3) (hpin 1 (by decide) (by decide)) rv
        (hpin 4 (by decide) (by decide)) (hpin 6 (by decide) (by decide))
#print axioms actual_prepared_pending
theorem actual_normalized_pending {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Field K] [CharZero K]
    [Algebra S K] [IsFractionRing S K] (W : IsDedekindDomain.HeightOneSpectrum S)
    [CharP (ResidueField (W.valuation K).valuationSubring) 31]
    (Q : Fin 10→K) (k : Fin 8) (hH : Q 0≠0) (hq : ∀ j,nrows (Scaled.ofVec Q) j=0)
    (hb : ∀ i : Fin 8,W.valuation K (Q (boundedIdx i))≤1)
    (ha : Q (boundedIdx k)=1) (hpr : ∀ i : Fin 8,i<k→ W.valuation K (Q (boundedIdx i))<1) :
    ∃ e : Fin 6, ∃ v : Fin 10→ResidueField (W.valuation K).valuationSubring,
      TablePending e 0 false false ∧ TableCuts v e 0 false false ∧
      ∀ j,evalTerms (chartTerms (tableMode e false false) j) v=0 := by
  let V:=W.valuation K
  let oi (i : Fin 3) : Fin 8:=⟨i.val,by omega⟩
  let ei (i : Fin 5) : Fin 8:=⟨i.val+3,by omega⟩
  have hOb (i : Fin 3) : boundedIdx (oi i)=oddIdx i := by fin_cases i <;> rfl
  have hEb (i : Fin 5) : boundedIdx (ei i)=evenIdx i := by fin_cases i <;> rfl
  have hib (i : Fin 3) : V (Q (oddIdx i))≤1 := by rw [←hOb i]; exact hb (oi i)
  have heb (i : Fin 5) : V (Q (evenIdx i))≤1 := by rw [←hEb i]; exact hb (ei i)
  by_cases hk : k.val<3
  · let d : Fin 3:=⟨k.val,hk⟩
    have hdk : oi d=k := Fin.ext rfl
    have hod : Q (oddIdx d)=1 := by rw [←hOb d,hdk]; exact ha
    have hp (i : Fin 3) (hi : i<d) : V (Q (oddIdx i))<1 := by
      rw [←hOb i]
      apply hpr
      exact hi
    obtain ⟨v,hP,hC,hz⟩:=actual_prepared_pending W Q 0 d false 1 (by decide) one_ne_zero
      (by intro h; cases h) hH hq
      (by intro i; simpa only [Bool.false_eq_true,ite_false,div_one] using hib i)
      (by intro i hi; simpa only [Bool.false_eq_true,ite_false,div_one] using hp i hi)
      (by simpa only [Bool.false_eq_true,ite_false,div_one] using hod) heb
      (by intro i hi; omega)
    exact ⟨0,v,hP,hC,hz⟩
  · let e : Fin 6:=⟨k.val-2,by omega⟩
    have he0 : e.val≠0 := by dsimp [e]; omega
    have hes (i : Fin 3) : V (Q (oddIdx i))<1 := by
      rw [←hOb i]
      apply hpr
      change i.val<k.val
      omega
    have he1 (i : Fin 5) (hi : e.val=i.val+1) : Q (evenIdx i)=1 := by
      rw [←hEb i]
      have hik : ei i=k := by
        apply Fin.ext
        change i.val+3=k.val
        dsimp [e] at hi
        omega
      rw [hik]; exact ha
    obtain ⟨d,δ,hδ,hδs,hodd,hodd1,hpres⟩:=actual_odd_direction V Q hH hes
    obtain ⟨v,hP,hC,hz⟩:=actual_prepared_pending W Q e d true δ (by simp [he0]) hδ (fun _=>hδs) hH hq
      (by simpa only [ite_true] using hodd)
      (by simpa only [ite_true] using hpres)
      (by simpa only [ite_true] using hodd1) heb he1
    exact ⟨e,v,hP,hC,hz⟩
#print axioms actual_normalized_pending
theorem actual_free_ninth_pending {S : Type*} {K : Type} [CommRing S] [IsDedekindDomain S] [Algebra ℤ S]
    [Field K] [CharZero K] [Algebra S K] [IsFractionRing S K]
    (v : IsDedekindDomain.HeightOneSpectrum S) [v.asIdeal.LiesOver prime31Ideal]
    (w : BRowBridge.RowInput K) (ha : w.a=0) (hb : w.b≠0)
    (hrows : ∀ j,BRowBridge.rows (X^32) w j=0) :
    ∃ p : K[X], ∃ hp : Irreducible p,
      letI : Fact (Irreducible p):=⟨hp⟩
      letI : FiniteDimensional K (AdjoinRoot p):=(AdjoinRoot.powerBasis hp.ne_zero).finite
      letI : IsDedekindDomain (integralClosure S (AdjoinRoot p)):=integralClosure.isDedekindDomain S K _
      letI : IsFractionRing (integralClosure S (AdjoinRoot p)) (AdjoinRoot p):=IsIntegralClosure.isFractionRing_of_finite_extension S K _ _
      ∃ W : IsDedekindDomain.HeightOneSpectrum (integralClosure S (AdjoinRoot p)),
        let V:=W.valuation (AdjoinRoot p)
        W.asIdeal.LiesOver v.asIdeal ∧ (v.valuation K).HasExtension V ∧
        CharP (ResidueField V.valuationSubring) 31 ∧
        ∃ e : Fin 6, ∃ z : Fin 10→ResidueField V.valuationSubring,
          TablePending e 0 false false ∧ TableCuts z e 0 false false ∧
          ∀ j,evalTerms (chartTerms (tableMode e false false) j) z=0 := by
  classical
  let : CharP (ResidueField (v.valuation K).valuationSubring) 31 := charP_of_injective_ringHom
    (mod31ToAdicResidue (L:=K) v).injective 31
  let input : Input K:=⟨w.b,w.d,w.f,w.g/w.b,w.x,w.t,w.u,w.c,w.s,w.r/w.b⟩
  have hsource : source input=w := by
    cases w
    simp [source,input,hb,← mul_div_assoc]
    exact ha.symm
  have hiRows : ∀ j,nrows (scaled input) j=0 := actual_ninth_rows_zero input hb (by simpa only [hsource] using hrows)
  let x : Fin 10→K:=(scaled input).vec
  have hxH : x 0≠0 := pow_ne_zero 2 hb
  have hx : ∀ j,nrows (Scaled.ofVec x) j=0 := by
    have he : Scaled.ofVec x=scaled input := by rfl
    rw [he]; exact hiRows
  obtain ⟨k,p,hp,W,hV,hW,Q,hH,hQ,hbQ,haQ,hprior⟩:=actual_physical_normalization v x hxH hx
  let : Fact (Irreducible p):=⟨hp⟩
  let L:=AdjoinRoot p
  let : CharZero L := ⟨fun m n h => Nat.cast_injective (R:=K) ((algebraMap K L).injective (by simpa only [map_natCast] using h))⟩
  let : FiniteDimensional K L:=(AdjoinRoot.powerBasis hp.ne_zero).finite
  let : IsDedekindDomain (integralClosure S L):=integralClosure.isDedekindDomain S K L
  let : IsFractionRing (integralClosure S L) L:=IsIntegralClosure.isFractionRing_of_finite_extension S K L _
  let V:=W.valuation L
  let : (v.valuation K).HasExtension V:=hV
  let hc31 : CharP (ResidueField V.valuationSubring) 31 := charP_of_injective_ringHom
    (algebraMap (ResidueField (v.valuation K).valuationSubring) (ResidueField V.valuationSubring)).injective 31
  let : CharP (ResidueField V.valuationSubring) 31 := hc31
  obtain ⟨e,z,hP,hC,hz⟩:=actual_normalized_pending W Q k hH hQ hbQ haQ hprior
  exact ⟨p,hp,W,hW,hV,hc31,e,z,hP,hC,hz⟩
#print axioms actual_free_ninth_pending
end
end MultiplicationBudget.BReflection.Ninth
