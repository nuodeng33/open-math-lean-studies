module
public import BReflection.FinitePolynomialSpread
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.RingTheory.AdjoinRoot
@[expose] public section
namespace MultiplicationBudget.BReflection
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000

theorem odd_rational_specialization_polynomials {σ ι ν : Type*} [Finite ι] [Finite ν]
    {E : Type*} [Field E] [CharZero E]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) E]
    [FiniteDimensional (FractionRing (MvPolynomial σ ℚ)) E]
    (ho : Odd (Module.finrank (FractionRing (MvPolynomial σ ℚ)) E))
    (Sys : ν→MvPolynomial ι ℚ) (x : ι→E)
    (hx : ∀ j, MvPolynomial.aeval x (Sys j)=0) :
    ∃ q : ℚ[X], q.Monic ∧ Irreducible q ∧ Odd q.natDegree ∧
      ∃ z : ι→ℚ[X], ∀ j, q ∣ MvPolynomial.aeval z (Sys j) := by
  classical
  let A:=MvPolynomial σ ℚ
  let K:=FractionRing A
  obtain ⟨t,ht⟩:=Field.exists_primitive_element K E
  let p:=minpoly K t
  have hpmon : p.Monic:=minpoly.monic (IsIntegral.of_finite K t)
  have hpdeg : p.natDegree=Module.finrank K E := (Field.primitive_element_iff_minpoly_natDegree_eq K t).mp ht
  have hRange : (Polynomial.aeval t : K[X]→ₐ[K]E).range=⊤ := by
    rw [←Algebra.adjoin_singleton_eq_range_aeval]
    exact (IntermediateField.adjoin_eq_top_iff).mp ht
  have hrep (i : ι) : ∃ z : K[X], Polynomial.aeval t z=x i := by
    exact (show x i∈(Polynomial.aeval t : K[X]→ₐ[K]E).range from by simp [hRange])
  choose rep hRep using hrep
  let evalt : K[X]→ₐ[ℚ]E := (Polynomial.aeval t : K[X]→ₐ[K]E).restrictScalars ℚ
  have hdiv (j : ν) : p ∣ MvPolynomial.aeval rep (Sys j) := by
    apply minpoly.dvd K t
    change evalt (MvPolynomial.aeval rep (Sys j))=0
    rw [MvPolynomial.comp_aeval_apply]
    have h : (fun i=>evalt (rep i))=x := funext hRep
    rw [h,hx]
  choose wit hWit using hdiv
  let I:=Unit ⊕ (ι ⊕ ν)
  let P : I→K[X] := Sum.elim (fun _=>p) (Sum.elim rep wit)
  obtain ⟨d,hd,Q,hQ⟩:=finite_polynomials_spread (A:=A) (F:=K) P
  let S:=Localization.Away d
  let g : S→+*K:=spreadEmbed d hd
  let p' : S[X]:=Q (Sum.inl ())
  let z' : ι→S[X]:=fun i=>Q (Sum.inr (Sum.inl i))
  let w' : ν→S[X]:=fun j=>Q (Sum.inr (Sum.inr j))
  have hP' : p'.map g=p := hQ (Sum.inl ())
  have hZ' (i : ι) : (z' i).map g=rep i := hQ (Sum.inr (Sum.inl i))
  have hW' (j : ν) : (w' j).map g=wit j := hQ (Sum.inr (Sum.inr j))
  have hginj : Function.Injective g:=spreadEmbed_injective d hd
  have hp'mon : p'.Monic := by
    apply Polynomial.monic_of_injective hginj
    rw [hP']; exact hpmon
  have hp'deg : p'.natDegree=Module.finrank K E := by
    rw [←Polynomial.natDegree_map_eq_of_injective hginj p',hP',hpdeg]
  have hId (j : ν) : MvPolynomial.aeval z' (Sys j)=p'*w' j := by
    apply Polynomial.map_injective g hginj
    rw [Polynomial.map_mul,hP',hW']
    let G : S[X]→ₐ[ℚ]K[X]:=Polynomial.mapAlgHom g.toRatAlgHom
    change G (MvPolynomial.aeval z' (Sys j))=p*wit j
    rw [MvPolynomial.comp_aeval_apply]
    have h : (fun i=>G (z' i))=rep := funext hZ'
    rw [h]
    exact hWit j
  have htgood : ∃ r : σ→ℚ, MvPolynomial.eval r d≠0 := by
    by_contra! h
    apply hd
    apply MvPolynomial.funext
    intro r
    simpa using h r
  obtain ⟨r,hr⟩:=htgood
  let e : S→+*ℚ := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hr)
  have hodd : Odd (p'.map e).natDegree := by rw [hp'mon.natDegree_map,hp'deg]; exact ho
  obtain ⟨q,hqo,hqm,hqi,hqd⟩ := (p'.map e).exists_odd_natDegree_monic_irreducible_factor hodd
  let z : ι→ℚ[X] := fun i=>(z' i).map e
  refine ⟨q,hqm,hqi,hqo,z,?_⟩
  intro j
  have hmap := congrArg (Polynomial.map e) (hId j)
  rw [Polynomial.map_mul] at hmap
  let G : S[X]→ₐ[ℚ]ℚ[X]:=Polynomial.mapAlgHom e.toRatAlgHom
  change G (MvPolynomial.aeval z' (Sys j))=(p'.map e)*(w' j).map e at hmap
  rw [MvPolynomial.comp_aeval_apply] at hmap
  change MvPolynomial.aeval z (Sys j)=(p'.map e)*(w' j).map e at hmap
  rw [hmap]
  exact dvd_mul_of_dvd_left hqd _

theorem odd_rational_specialization {σ ι ν : Type*} [Finite ι] [Finite ν]
    {E : Type*} [Field E] [CharZero E]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) E]
    [FiniteDimensional (FractionRing (MvPolynomial σ ℚ)) E]
    (ho : Odd (Module.finrank (FractionRing (MvPolynomial σ ℚ)) E))
    (Sys : ν→MvPolynomial ι ℚ) (x : ι→E) (hx : ∀ j, MvPolynomial.aeval x (Sys j)=0) :
    ∃ q : ℚ[X], Irreducible q ∧ Odd (Module.finrank ℚ (AdjoinRoot q)) ∧
      ∃ y : ι→AdjoinRoot q, ∀ j, MvPolynomial.aeval y (Sys j)=0 := by
  obtain ⟨q,hqm,hqi,hqo,z,hz⟩:=odd_rational_specialization_polynomials ho Sys x hx
  refine ⟨q,hqi,?_,fun i=>Polynomial.aeval (AdjoinRoot.root q) (z i),?_⟩
  · change Odd (Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {q}))
    rw [finrank_quotient_span_eq_natDegree]
    exact hqo
  · intro j
    have h := MvPolynomial.comp_aeval_apply z (Polynomial.aeval (AdjoinRoot.root q)) (Sys j)
    have hzero : Polynomial.aeval (AdjoinRoot.root q) (MvPolynomial.aeval z (Sys j))=0 := by
      rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_eq_zero]
      exact hz j
    exact h.symm.trans hzero
theorem odd_rational_specialization_guards {σ ι ν γ : Type*} [Finite ι] [Finite ν] [Finite γ]
    {E : Type*} [Field E] [CharZero E]
    [Algebra (FractionRing (MvPolynomial σ ℚ)) E]
    [FiniteDimensional (FractionRing (MvPolynomial σ ℚ)) E]
    (ho : Odd (Module.finrank (FractionRing (MvPolynomial σ ℚ)) E))
    (Sys : ν→MvPolynomial ι ℚ) (Guard : γ→MvPolynomial ι ℚ) (x : ι→E)
    (hx : ∀ j, MvPolynomial.aeval x (Sys j)=0)
    (hg : ∀ j, MvPolynomial.aeval x (Guard j)≠0) :
    ∃ q : ℚ[X], Irreducible q ∧ Odd (Module.finrank ℚ (AdjoinRoot q)) ∧
      ∃ y : ι→AdjoinRoot q,
        (∀ j, MvPolynomial.aeval y (Sys j)=0) ∧
        (∀ j, MvPolynomial.aeval y (Guard j)≠0) := by
  let Sys' : ν⊕γ→MvPolynomial (ι⊕γ) ℚ := Sum.elim
    (fun j=>MvPolynomial.rename Sum.inl (Sys j))
    (fun j=>MvPolynomial.rename Sum.inl (Guard j)*MvPolynomial.X (Sum.inr j)-1)
  let x' : ι⊕γ→E := Sum.elim x (fun j=>(MvPolynomial.aeval x (Guard j))⁻¹)
  have hxe : x' ∘ Sum.inl=x := rfl
  have hx' (j : ν⊕γ) : MvPolynomial.aeval x' (Sys' j)=0 := by
    cases j with
    | inl j =>
      change MvPolynomial.aeval x' (MvPolynomial.rename Sum.inl (Sys j))=0
      rw [MvPolynomial.aeval_rename,hxe,hx]
    | inr j =>
      change MvPolynomial.aeval x' (MvPolynomial.rename Sum.inl (Guard j)*MvPolynomial.X (Sum.inr j)-1)=0
      rw [map_sub,map_mul,MvPolynomial.aeval_rename,hxe,MvPolynomial.aeval_X,map_one]
      change MvPolynomial.aeval x (Guard j)*(MvPolynomial.aeval x (Guard j))⁻¹-1=0
      rw [mul_inv_cancel₀ (hg j),sub_self]
  obtain ⟨q,hqi,hqd,y',hy'⟩ := odd_rational_specialization ho Sys' x' hx'
  let y : ι→AdjoinRoot q := y' ∘ Sum.inl
  have : Nontrivial (AdjoinRoot q) := Ideal.Quotient.nontrivial_iff.mpr (by intro he; exact hqi.not_isUnit (Ideal.span_singleton_eq_top.mp he))
  refine ⟨q,hqi,hqd,y,?_,?_⟩
  · intro j
    simpa only [Sys',Sum.elim_inl,MvPolynomial.aeval_rename,y] using hy' (Sum.inl j)
  · intro j hz
    have h := hy' (Sum.inr j)
    change MvPolynomial.aeval y' (MvPolynomial.rename Sum.inl (Guard j)*MvPolynomial.X (Sum.inr j)-1)=0 at h
    rw [map_sub,map_mul,MvPolynomial.aeval_rename,MvPolynomial.aeval_X,map_one] at h
    change MvPolynomial.aeval y (Guard j)*y' (Sum.inr j)-1=0 at h
    rw [hz,zero_mul,zero_sub] at h
    exact one_ne_zero (neg_eq_zero.mp h)
#print axioms odd_rational_specialization_guards
#print axioms odd_rational_specialization_polynomials
#print axioms odd_rational_specialization
end
end MultiplicationBudget.BReflection
