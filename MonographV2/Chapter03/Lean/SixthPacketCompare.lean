import SixthPacketOrders
import SixthPacketDeck

/-! Count actual parameter preimages in a common power series extension.
For τ = X^15 the equation for τ² becomes an n-th power for both orders.
The witnesses land in the original power series ring, so evaluating a
formal series at a nonzero scalar is unnecessary. -/
namespace MF25.ReflectionSixthPacket
open PowerSeries
open Polynomial (nthRootsFinset mem_nthRootsFinset nthRootsFinset_def card_nthRoots)
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
variable {K : Type} [Field K]

abbrev LocalFiber (T τ : K⟦X⟧) :=
  {z : K⟦X⟧ // constantCoeff z = 0 ∧ T.subst z = τ^2}

lemma inverse_subst {P Q z : K⟦X⟧} (hp : constantCoeff P=0)
    (hz : constantCoeff z=0) (h : Q.subst P=X) :
    Q.subst (P.subst z)=z := by
  have ha : HasSubst P := HasSubst.of_constantCoeff_zero' hp
  have hb : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  rw [←subst_comp_subst_apply ha hb Q,h,subst_X hb]

theorem local_fiber_equiv {n : ℕ} (hn : 0<n) (T τ P Q : K⟦X⟧)
    (ht : constantCoeff τ=0) (hp : P^n=T) (hp0 : constantCoeff P=0)
    (hq0 : constantCoeff Q=0) (hpq : P.subst Q=X) (hqp : Q.subst P=X) :
    Nonempty (LocalFiber T τ ≃ ↥(nthRootsFinset n (τ^2))) := by
  have root (z : K⟦X⟧) (hz : constantCoeff z=0) :
      P.subst z ∈ nthRootsFinset n (τ^2) ↔ T.subst z=τ^2 := by
    have h : HasSubst z := HasSubst.of_constantCoeff_zero' hz
    rw [mem_nthRootsFinset hn,←subst_pow h,hp]
  let f : LocalFiber T τ → ↥(nthRootsFinset n (τ^2)) :=
    fun z => ⟨P.subst z.val,(root z.val z.property.1).mpr z.property.2⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b h
    have hs : P.subst a.val=P.subst b.val := congrArg Subtype.val h
    apply Subtype.ext
    rw [←inverse_subst hp0 a.property.1 hqp,hs,inverse_subst hp0 b.property.1 hqp]
  · intro a
    have ha := (mem_nthRootsFinset hn _).mp a.property
    have h0 : constantCoeff a.val=0 := by
      apply eq_zero_of_pow_eq_zero (n:=n)
      rw [←map_pow,ha,map_pow,ht,zero_pow (by decide)]
    have eq := inverse_subst hq0 h0 hpq
    have hq : constantCoeff (Q.subst a.val)=0 := constantCoeff_subst_eq_zero h0 Q hq0
    have hm : P.subst (Q.subst a.val) ∈ nthRootsFinset n (τ^2) := eq.symm ▸ a.property
    exact ⟨⟨Q.subst a.val,hq,(root _ hq).mp hm⟩,Subtype.ext eq⟩

variable [CharZero K] [IsAlgClosed K]

theorem scale_roots {n : ℕ} (hn : 0<n) (τ U : K⟦X⟧) (hu : U≠0)
    (h : U^n=τ^2) : Nonempty (↥(nthRootsFinset n (τ^2)) ≃ ↥(nthRootsFinset n (1:K))) := by
  classical
  let f : ↥(nthRootsFinset n (1:K)) → ↥(nthRootsFinset n (τ^2)) :=
    fun z => ⟨C z.val*U,by
      rw [mem_nthRootsFinset hn,mul_pow,←map_pow,
        (mem_nthRootsFinset hn _).mp z.property,map_one,one_mul,h]⟩
  have inj : Function.Injective f := by
    intro a b e
    have he : C a.val * U = C b.val * U := congrArg Subtype.val e
    apply Subtype.ext
    have hC := mul_right_cancel₀ hu he
    simpa only [constantCoeff_C] using congrArg constantCoeff hC
  have le := Fintype.card_le_of_injective f inj
  have ge : Fintype.card ↥(nthRootsFinset n (τ^2)) ≤ Fintype.card ↥(nthRootsFinset n (1:K)) := by
    rw [Fintype.card_coe,Fintype.card_coe,distinct_roots n hn _ one_ne_zero,nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots n _)
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,le_antisymm le ge⟩
  exact ⟨(Equiv.ofBijective f hf).symm⟩

/-- Every one of the n formal preimages has a distinct parameter.
The substitution inverse supplies both injectivity and surjectivity. -/
theorem local_order_count (i : Fin 4) (v : K) (hv : v ≠ 0)
    (w V₀ T : K⟦X⟧)
    (hw : ∃ W : K⟦X⟧, w=X^(wOrder i)*W ∧ constantCoeff W ≠ 0)
    (hV : ∃ U : K⟦X⟧, V₀=X^4*U ∧ constantCoeff U ≠ 0)
    (hT : T*X^3*C v^2=w^2*V₀) :
    Nonempty (LocalFiber T (X^15) ≃ ↥(nthRootsFinset (branchOrder i) (1:K))) := by
  obtain ⟨P,Q,hP,hp,hq,hpq,hqp⟩ := packet_parameter i v hv w V₀ T hw hV hT
  have hn : 0<branchOrder i := by unfold branchOrder;omega
  obtain ⟨e⟩ := local_fiber_equiv hn T (X^15) P Q (by simp) hP hp hq hpq hqp
  let k := if i.val<2 then 10 else 2
  have he : ((X:K⟦X⟧)^k)^(branchOrder i)=(X^15)^2 := by
    rw [←pow_mul,←pow_mul]
    congr 1
    fin_cases i <;> decide
  obtain ⟨f⟩ := scale_roots hn ((X:K⟦X⟧)^15) (X^k) (pow_ne_zero _ X_ne_zero) he
  exact ⟨e.trans f⟩

#print axioms inverse_subst
#print axioms local_fiber_equiv
#print axioms scale_roots
#print axioms local_order_count
end
end MF25.ReflectionSixthPacket

/-! Passage between a four-branch decomposition and the original chart.
K is the algebraically closed constant field. E can be the algebraic
closure of a different field containing the parameterized solutions. -/
namespace MF25.ReflectionSixthPacket
open PowerSeries
open Polynomial (nthRootsFinset mem_nthRootsFinset)
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 22000

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]

abbrev SeriesSolutions (T : Fin 4 → K⟦X⟧) := Σ i : Fin 4, LocalFiber (T i) (X^15)

theorem series_solutions (v : K) (hv : v≠0) (w V T : Fin 4 → K⟦X⟧)
    (hw : ∀ i, ∃ W : K⟦X⟧, w i=X^(wOrder i)*W ∧ constantCoeff W ≠ 0)
    (hV : ∀ i, ∃ U : K⟦X⟧, V i=X^4*U ∧ constantCoeff U ≠ 0)
    (hT : ∀ i, T i*X^3*C v^2=(w i)^2*V i) :
    Nonempty (SeriesSolutions T ≃ NormalizedPoints (1:K)) := by
  have e (i : Fin 4) : Nonempty (LocalFiber (T i) (X^15) ≃
        ↥(nthRootsFinset (branchOrder i) ((1:K)^2))) := by
    rw [one_pow]
    exact local_order_count i v hv (w i) (V i) (T i) (hw i) (hV i) (hT i)
  exact ⟨Equiv.sigmaCongrRight (fun i => Classical.choice (e i))⟩

namespace Chart

/-- The cardinality formula is conditional only on a normalized family
stable under rotation and its identification with the four series fibers.
No cardinality or finiteness of the original solution set is assumed. -/
theorem packet_from_series (v : K) (hv : v≠0) (w V T : Fin 4 → K⟦X⟧)
    (hw : ∀ i, ∃ W : K⟦X⟧, w i=X^(wOrder i)*W ∧ constantCoeff W ≠ 0)
    (hV : ∀ i, ∃ U : K⟦X⟧, V i=X^4*U ∧ constantCoeff U ≠ 0)
    (hT : ∀ i, T i*X^3*C v^2=(w i)^2*V i)
    (A : E → Normal E → Prop) (h : E) (hh : h≠0) (stable : ClosedUnderRotation A)
    (identify : ChartPoints A h ≃ SeriesSolutions T) :
    Nat.card (ChartPoints A h)=36 ∧ Nat.card (Originals A h)=12 := by
  classical
  obtain ⟨e⟩ := series_solutions v hv w V T hw hV hT
  have hc : Nat.card (ChartPoints A h)=36 := by
    rw [Nat.card_congr (identify.trans e),Nat.card_eq_fintype_card]
    exact normalized_count _ one_ne_zero
  let g := liftEquiv A h hh stable
  let : Finite (Lifts A h) := Finite.of_injective _
    (g.trans (identify.trans e)).injective
  have surj : Function.Surjective (fun p : Lifts A h => p.1) := by
    intro x
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (1/x.val.F) (by decide : 0<3)
    exact ⟨⟨x,z,(mem_nthRootsFinset (by decide : 0<3) _).mpr hz⟩,rfl⟩
  let : Finite (Originals A h) := Finite.of_surjective _ surj
  let : Fintype (Originals A h) := Fintype.ofFinite _
  have ht : Nat.card (Lifts A h)=36 := (Nat.card_congr g).trans hc
  have h3 (x : Originals A h) : Fintype.card ↥(nthRootsFinset 3 (1/x.val.F))=3 := by
    rw [Fintype.card_coe]
    exact distinct_roots 3 (by decide) _ (one_div_ne_zero x.property.1)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma] at ht
  simp only [h3,Finset.sum_const,Finset.card_univ,smul_eq_mul] at ht
  refine ⟨hc,?_⟩
  rw [Nat.card_eq_fintype_card]
  omega

#print axioms packet_from_series
end Chart
#print axioms series_solutions
end
end MF25.ReflectionSixthPacket

/-! A common power series extension suffices to compare all branches.
A nonzero parameter with zero constant term preserves the distinction
between leading orders and between two different leading coefficients. -/
namespace MF25.ReflectionSixthPacket
open PowerSeries
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 19000
variable {K : Type} [Field K]

lemma constant_substitute (z A : K⟦X⟧) (hz : constantCoeff z=0) :
    constantCoeff (A.subst z)=constantCoeff A := by
  exact constantCoeff_subst_of_constantCoeff_zero hz A

lemma order_le_of_eq {z A B : K⟦X⟧} {m n : ℕ} (hz : constantCoeff z=0) (hn : z≠0)
    (ha : constantCoeff A≠0) (he : (X^m*A).subst z=(X^n*B).subst z) :
    n≤m := by
  by_contra! h
  have hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  have e : X^n*B = (X:K⟦X⟧)^m*(X^(n-m)*B) := by
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h.le]
  rw [e,subst_mul hs,subst_mul hs (X^m) _,subst_pow hs,subst_X hs] at he
  have hh := mul_left_cancel₀ (pow_ne_zero m hn) he
  have e1 := congrArg constantCoeff hh
  rw [constant_substitute z A hz,constant_substitute z _ hz,map_mul,map_pow,
    constantCoeff_X,zero_pow (Nat.sub_pos_of_lt h).ne',zero_mul] at e1
  exact ha e1

theorem distinct_branch (W : Fin 4 → K⟦X⟧) (hw : ∀ i, constantCoeff (W i)≠0)
    (hd : ∀ i j, wOrder i=wOrder j → constantCoeff (W i)=constantCoeff (W j) → i=j)
    {z : K⟦X⟧} (hz : constantCoeff z=0) (hn : z≠0) {i j : Fin 4}
    (he : (X^(wOrder i)*W i).subst z=(X^(wOrder j)*W j).subst z) : i=j := by
  have ho := le_antisymm (order_le_of_eq hz hn (hw j) he.symm) (order_le_of_eq hz hn (hw i) he)
  have hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  rw [ho,subst_mul hs,subst_mul hs (X^(wOrder j)) _,subst_pow hs,subst_X hs] at he
  have eq := congrArg constantCoeff (mul_left_cancel₀ (pow_ne_zero _ hn) he)
  rw [constant_substitute z _ hz,constant_substitute z _ hz] at eq
  exact hd _ _ ho eq

theorem parameter_nonzero {T z : K⟦X⟧} (ht : constantCoeff T=0)
    (he : T.subst z=((X:K⟦X⟧)^15)^2) : z≠0 := by
  intro hz
  rw [hz,subst_zero_of_constantCoeff_zero ht] at he
  exact pow_ne_zero 2 (pow_ne_zero 15 X_ne_zero) he.symm

theorem parameter_relation {E : Type} [Field E] (ι : K⟦X⟧ →+* E)
    (v : K) (w V T z : K⟦X⟧)
    (hT : T*X^3*C v^2=w^2*V)
    (hz : constantCoeff z=0) (he : T.subst z=((X:K⟦X⟧)^15)^2) :
    (ι ((X:K⟦X⟧)^15)*ι (C v))^2*ι z^3=ι (w.subst z)^2*ι (V.subst z) := by
  have hs : HasSubst z := HasSubst.of_constantCoeff_zero' hz
  have hs' := congrArg (fun p : K⟦X⟧ => p.subst z) hT
  change (T*X^3*C v^2).subst z=(w^2*V).subst z at hs'
  rw [subst_mul hs,subst_mul hs,subst_mul hs,subst_pow hs,subst_pow hs,
    subst_pow hs,subst_X hs,subst_C,he] at hs'
  have ht : ((X:K⟦X⟧)^15)^2*z^3*C v^2=(w.subst z)^2*V.subst z := hs'
  have h := congrArg ι ht
  simp only [map_mul,map_pow] at h
  rw [←h,mul_pow,map_pow]
  ring

#print axioms distinct_branch
#print axioms parameter_nonzero
#print axioms parameter_relation
end
end MF25.ReflectionSixthPacket
