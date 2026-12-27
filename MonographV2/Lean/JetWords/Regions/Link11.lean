import JetWords.Regions.Link10
import SevenPhysicalPrefixWindow
import JetWords.Regions.Link02
import SevenCentralScaledRawSlots

-- SevenCertifiedPhysicalWindowZero.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

/-- The actual measurable physical failure indicator is zero precisely
when the high point is outside the residual or at least one original
certified t/k cell succeeds. -/
theorem originalPhysicalFailureFn_zero_cases (R c:ℝ) (z:Fin 37→ℝ) (u:Fin 2→ℝ)
    (hzero:originalPhysicalFailureFn R c z u=0) :
    u∉sevenTKBad R c ∨ ∃ n:Fin 24,∃ k:Fin 288,u∈originalPhysicalCellGood R c z n.val k.val := by
  by_cases h:u∈sevenTKBad R c
  · right
    by_contra hn
    have hf:u∈originalPhysicalFailureSet R c z := by
      refine ⟨h,?_⟩
      intro hu
      obtain ⟨n,hn'⟩ := mem_iUnion.mp hu
      obtain ⟨k,hk'⟩ := mem_iUnion.mp hn'
      exact hn ⟨n,k,hk'⟩
    unfold originalPhysicalFailureFn at hzero
    rw [Set.indicator_of_mem hf] at hzero
    norm_num at hzero
  · exact Or.inl h

#print axioms originalPhysicalFailureFn_zero_cases
end
end ChapterSixVolume
end

-- SevenPhysicalFullDecode.lean
section
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

theorem sevenTranslatedBlock_degree (D:ℕ) (v:ℕ → ℝ) (a c δ:ℝ):
    (sevenTranslatedBlock D v a c δ).natDegree≤D+2:=by
  unfold sevenTranslatedBlock
  have ht (u:ℝ) (i:ℕ) (hi:i≤D+2):
      (C u*(X+C (-c))^i:Polynomial ℝ).natDegree≤D+2:=by
    have hb : ((X+C (-c):Polynomial ℝ)^i).natDegree ≤ i := by
      have hd : (X+C (-c):Polynomial ℝ).natDegree=1:=natDegree_X_add_C (-c)
      have hh:=natDegree_pow_le (p:=(X+C (-c):Polynomial ℝ)) (n:=i)
      rw [hd,mul_one] at hh
      exact hh
    exact (natDegree_C_mul_le _ _).trans (hb.trans hi)
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact ht _ _ (by have :=Finset.mem_range.mp hi;omega)
    · exact ht _ _ (by omega)
  · exact ht _ _ le_rfl

private theorem sevenSumRangePairs (f:ℕ → Polynomial ℝ) (n:ℕ):
    (∑ k∈Finset.range (2*n),f k)=
      (∑ i∈Finset.range n,f (2*i))+(∑ i∈Finset.range n,f (2*i+1)):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    simp only [show 2*(n+1)=2*n+1+1 by omega,
      Finset.sum_range_succ,ih]
    abel

private theorem sevenSumRange45 (f:ℕ → Polynomial ℝ):
    (∑ k∈Finset.range 45,f k)=
      (∑ i∈Finset.range 23,f (2*i))+(∑ i∈Finset.range 22,f (2*i+1)):=by
  calc
    _=(∑ i∈Finset.range 22,f (2*i))+
      (∑ i∈Finset.range 22,f (2*i+1))+f 44:=by
      change (∑ k∈Finset.range (2*22+1),f k)=_
      rw [Finset.sum_range_succ,sevenSumRangePairs]
    _=_:=by
      have hs:(∑ i∈Finset.range 23,f (2*i))=
        (∑ i∈Finset.range 22,f (2*i))+f 44:=by
        change (∑ i∈Finset.range (22+1),f (2*i))=_
        rw [Finset.sum_range_succ]
      rw [hs]
      abel

private theorem sevenCoeffComp (p Z:Polynomial ℝ) (n:ℕ) (hp:p.natDegree<n):
    p.comp Z=∑ i∈Finset.range n,C (p.coeff i)*Z^i:=by
  calc
    _=(∑ i∈Finset.range n,C (p.coeff i)*X^i).comp Z:=
      congrArg (fun q:Polynomial ℝ=>q.comp Z) (p.as_sum_range_C_mul_X_pow' hp)
    _=_:=by simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp]

/-- Decode every translated slot, including the four free ones, as the
actual even and odd polynomial blocks composed with X²+c. -/
theorem sevenPhysicalSlots_decode_blocks (y:ℕ → ℝ) (c γ Δ:ℝ) (hγ:γ≠0):
    decodeSlots ((X:Polynomial ℝ)^2+C c) (C γ*X) (sevenPhysicalSlots y c γ Δ)=
      (sevenPhysicalEvenBlock y c).comp (X^2+C c)+
        X*(sevenPhysicalOddBlock y c γ Δ).comp (X^2+C c):=by
  let Z:Polynomial ℝ:=X^2+C c
  let E:=sevenPhysicalEvenBlock y c
  let O:=sevenPhysicalOddBlock y c γ Δ
  let f:=fun k=>sevenPhysicalSlot y c γ Δ k • slotBasis Z (C γ*X) k
  have he (i:ℕ):f (2*i)=C (E.coeff i)*Z^i:=by
    have hm:(2*i)%2=0:=by omega
    have hd:(2*i)/2=i:=by omega
    simp only [f,sevenPhysicalSlot,slotBasis,hm,hd,ite_true,mul_one,smul_eq_C_mul]
    rfl
  have ho (i:ℕ):f (2*i+1)=X*(C (O.coeff i)*Z^i):=by
    have hm:¬(2*i+1)%2=0:=by omega
    have hd:(2*i+1)/2=i:=by omega
    simp only [f,sevenPhysicalSlot,slotBasis,hm,hd,ite_false,smul_eq_C_mul]
    change C (O.coeff i/γ)*(Z^i*(C γ*X))=_
    have hc:C (O.coeff i/γ)*C γ=C (O.coeff i):=by
      rw [←C_mul,div_mul_cancel₀ _ hγ]
    calc
      _=X*((C (O.coeff i/γ)*C γ)*Z^i):=by ring
      _=_:=by rw [hc]
  have hE : E.natDegree < 23 := by
    have h:=sevenTranslatedBlock_degree 20 (fun i=>y (2*i)) 1 c 0
    exact lt_of_le_of_lt h (by decide)
  have hO : O.natDegree < 22 := by
    have h:=sevenTranslatedBlock_degree 18 (fun i=>y (2*i+1)) γ c Δ
    exact lt_of_le_of_lt h (by decide)
  change (∑ k:Fin 45,f k.val)=E.comp Z+X*O.comp Z
  rw [Fin.sum_univ_eq_sum_range,sevenSumRange45]
  simp only [he,ho,←Finset.mul_sum]
  rw [←sevenCoeffComp E Z 23 hE,←sevenCoeffComp O Z 22 hO]

theorem sevenTranslatedBlock_comp_square (D:ℕ) (v:ℕ→ℝ) (a c δ:ℝ):
    (sevenTranslatedBlock D v a c δ).comp (X^2+C c)=
      (∑ i∈Finset.range (D+1),C (v i)*((X:Polynomial ℝ)^2)^i)+
      C (a*(D+2:ℕ)*c+δ)*(X^2)^(D+1)+C a*(X^2)^(D+2):=by
  have hz:(X^2+C c:Polynomial ℝ)+C (-c)=X^2:=by
    rw [add_assoc,←C_add,add_neg_cancel,C_0,add_zero]
  simp only [sevenTranslatedBlock,add_comp,sum_comp,mul_comp,C_comp,pow_comp,X_comp,hz]

/-- The literal centered monic raw output, Y42=22c, Y41=gamma,
Y39=20c gamma+Delta; all four free raw entries are retained. -/
def sevenRawPhysicalPolynomial (y:ℕ → ℝ) (c γ Δ:ℝ):Polynomial ℝ:=
  ((∑ i∈Finset.range 21,C (y (2*i))*((X:Polynomial ℝ)^2)^i)+
    C (22*c)*(X^2)^21+(X^2)^22)+
  X*((∑ i∈Finset.range 19,C (y (2*i+1))*((X:Polynomial ℝ)^2)^i)+
    C (γ*20*c+Δ)*(X^2)^19+C γ*(X^2)^20)

theorem sevenPhysicalSlots_decode_raw (y:ℕ → ℝ) (c γ Δ:ℝ) (hγ:γ≠0):
    decodeSlots ((X:Polynomial ℝ)^2+C c) (C γ*X)
      (sevenPhysicalSlots y c γ Δ)=sevenRawPhysicalPolynomial y c γ Δ:=by
  rw [sevenPhysicalSlots_decode_blocks _ _ _ _ hγ]
  unfold sevenPhysicalEvenBlock sevenPhysicalOddBlock sevenRawPhysicalPolynomial
  rw [sevenTranslatedBlock_comp_square,sevenTranslatedBlock_comp_square]
  norm_num

/-- Actual original good-prefix window to the genuine same raw target
in seven products once the 36 original box-0 residual rows are checked. -/
theorem sevenPhysicalWindow_computes_from_mode0_rows (n k:ℕ) (c γ Δ q t κ:ℝ)
    (hn:0<n) (ht0:0<t) (ht:t≤(A:ℝ)*n/B)
    (hk:(k:ℝ)/2880≤κ) (hκ:0<κ) (hq0:0≤q) (hq:q≤1)
    (hc:|c|=q/22) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (z:Fin 36→ℝ) (hz:z∈actualFinPrefixGood n k c γ Δ)
    (y:ℕ → ℝ) (hy:∀ j∈slots,y j=actualPhysicalPrefixRows z j)
    (hrows:∀ v:SevenConeJoin,(∀ j,|v j|≤1)→∀ i:Fin 36,
      |(sevenMode0Data.B0.mulVec (sevenConeBoxRoot sevenMode0Data
        (sevenConeNormalizedPoint sevenMode0Data v))) i-
        sevenMode0Data.r i*leftPart (m:=36) (n:=38) v i|<sevenMode0Data.r i):
    Computes (inputs ℝ) 7 (sevenRawPhysicalPolynomial y c γ Δ):=by
  obtain ⟨hΩ,htop,hb,hγb,hcb⟩:=sevenPhysicalWindow_coneGuards n k c γ Δ q t κ
    hn ht0 ht hk hκ hq0 hq hc hγ hΔ z hz y hy
  have h0:γ≠0:=by
    intro h
    rw [h,abs_zero] at hγ
    nlinarith
  have h:=sevenMode0Computes_from_normalized_rows c γ (Δ/γ)
    (sevenPhysicalSlots y c γ Δ) hΩ htop hb hγb hcb hrows
  rw [sevenPhysicalSlots_decode_raw _ _ _ _ h0] at h
  exact h

#print axioms sevenPhysicalSlots_decode_raw
#print axioms sevenPhysicalWindow_computes_from_mode0_rows
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailureTotal.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 250000
attribute [local irreducible] actualAnchorPartitionSet physicalAnchorRadius physicalAnchorShift physicalAnchorDirection originalPhysicalFailureSet originalPhysicalFailureFn sevenTKBad sevenTKChart sevenTGrid sevenKGrid sevenSign actualTKCellFamilyIndicator certifiedPhysicalFailureTotal
/-- UNCONDITIONAL exact numerical-measure theorem for the actual original
certified prefix failure region in the physical coefficient cube.
The remaining separate semantic step is that every point certified by
these windows really has a seven-product circuit. -/
theorem certifiedPhysicalFailureTotal_probability_strict :
    (∫⁻ y,∫⁻ u,certifiedPhysicalFailureTotal y u ∂cubeLaw (Fin 2) ∂cubeLaw (Fin 37)) <
       ENNReal.ofReal (17278/1000000:ℝ) := by
  refine actualPhysicalFailureProbability_strict certifiedPhysicalFailureTotal certifiedPhysicalFailureTotal_measurable_high ?_ ?_
  · intro a b y hy u hu _
    rw [certifiedPhysicalFailureTotal_eq a b y u hy]
    unfold originalPhysicalFailureFn
    apply Set.indicator_of_notMem
    intro h
    unfold originalPhysicalFailureSet at h
    exact hu h.1
  · intro a b y hy g d n hn k hk t ht κ hk'
    rw [certifiedPhysicalFailureTotal_eq a b y _ hy]
    exact originalPhysicalFailureFn_local (physicalAnchorRadius a y) (physicalAnchorShift a b y)
      (physicalAnchorRadius_pos a b y hy) (physicalAnchorDirection a b y) g d n hn k hk t κ ht hk'

#print axioms certifiedPhysicalFailureTotal_probability_strict
end
end ChapterSixVolume
end

-- SevenCentralWindowFormula.lean
section
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Discard only coefficients below the retained row and the single
specified top monomial. This is exactly the original central translation. -/
theorem sevenCentralTaylor_trim (f g:Polynomial ℝ) (r:ℝ) (n lo i:ℕ)
    (hf : f.natDegree ≤ n) (hg : g.natDegree < n)
    (he : ∀ j : ℕ, lo ≤ j → j < n → g.coeff j = f.coeff j) (hi : lo ≤ i):
    (taylor (-r) g).coeff i=(taylor (-r) f).coeff i-
      f.coeff n*(Nat.choose n i:ℝ)*(-r)^(n-i):=by
  rw [sevenTaylorCoeffRange g (-r) n i hg.le,sevenTaylorCoeffRange f (-r) n i hf]
  have hsum:(∑ j∈Finset.range (n+1), f.coeff j*(Nat.choose j i:ℝ)*(-r)^(j-i))-
      (∑ j∈Finset.range (n+1),g.coeff j*(Nat.choose j i:ℝ)*(-r)^(j-i))=
      f.coeff n*(Nat.choose n i:ℝ)*(-r)^(n-i):=by
    rw [←Finset.sum_sub_distrib,Finset.sum_eq_single n]
    · rw [coeff_eq_zero_of_natDegree_lt hg]
      ring
    · intro j hj hn
      have hlt:j<n:=by have :=Finset.mem_range.mp hj;omega
      by_cases h:lo≤j
      · rw [he j h hlt,sub_self]
      · rw [Nat.choose_eq_zero_of_lt (show j < i by omega)]
        simp
    · intro hn
      exact (hn (Finset.mem_range.mpr (by omega))).elim
  linarith

theorem sevenTranslatedBlock_taylor (D:ℕ) (v:ℕ→ℝ) (a c ξ r:ℝ):
    taylor (-r) (sevenTranslatedBlock D v a c ξ)=
      sevenTranslatedBlock D v a (c+r) (ξ-a*(D+2:ℕ)*r):=by
  have hX:taylor (-r) (X+C (-c):Polynomial ℝ)=X+C (-(c+r)):=by
    rw [map_add,taylor_X,taylor_C,add_assoc,←C_add]
    congr 2
    ring
  unfold sevenTranslatedBlock
  simp only [map_add,map_sum,taylor_mul,taylor_C,taylor_pow,hX]
  have h:a*(D+2:ℕ)*c+ξ=a*(D+2:ℕ)*(c+r)+(ξ-a*(D+2:ℕ)*r):=by ring
  have hC:C (a*(D+2:ℕ)*c)+C ξ=C (a*(D+2:ℕ)*(c+r))+C (ξ-a*(D+2:ℕ)*r):=by
    rw [←C_add,←C_add,h]
  rw [hC]

def sevenCentralRawSum (D i:ℕ) (v:ℕ→ℝ) (δ:ℝ):ℝ:=
  v i+∑ l∈sevenHigherRows D i,v l*(Nat.choose l i:ℝ)*δ^(l-i)

def sevenCentralShiftRest (D i:ℕ) (δ r:ℝ):ℝ:=
  (Nat.choose (D+2) i:ℝ) *
    (-((D+1-i:ℕ):ℝ)*δ^(D+2-i)-((D+2-i:ℕ):ℝ)*r*δ^(D+1-i))

def sevenCentralShiftConst (D i:ℕ) (r:ℝ):ℝ:=
  -(Nat.choose (D+2) i:ℝ)*(-r)^(D+2-i)

/-- Original Dni formula, without replacing the signed constant or the
separate xi term by a looser estimate. -/
theorem sevenCentralTranslatedRow (D i lo:ℕ) (v:ℕ→ℝ) (a c ξ r:ℝ)
    (g:Polynomial ℝ) (hi : i ≤ D) (hlo : lo ≤ i) (hg : g.natDegree < D + 2)
    (he : ∀ j : ℕ, lo ≤ j → j < D + 2 → g.coeff j = (sevenTranslatedBlock D v a c ξ).coeff j):
    (taylor (-r) g).coeff i=
      sevenCentralRawSum D i v (-(c+r))+
      a*(sevenCentralShiftRest D i (-(c+r)) r+sevenCentralShiftConst D i r)+
      ξ*(Nat.choose (D+1) i:ℝ)*(-(c+r))^(D+1-i):=by
  rw [sevenCentralTaylor_trim _ _ r (D+2) lo i (sevenTranslatedBlock_degree _ _ _ _ _) hg he hlo,
    sevenTranslatedBlock_taylor,sevenTranslatedBlock_coeff _ _ _ _ _ _ hi,
    sevenTranslatedBlock_high_coeff D (D+2) _ a c ξ (by omega)]
  have hz:Nat.choose (D+1) (D+2)=0:=Nat.choose_eq_zero_of_lt (by omega)
  have hc:(Nat.choose (D+1) i:ℝ)*(D+2:ℕ)=
      (Nat.choose (D+2) i:ℝ)*(D+2-i:ℕ):=by
    exact_mod_cast Nat.choose_mul_succ_eq (D+1) i
  simp only [hz,Nat.cast_zero,mul_zero,zero_add,Nat.choose_self,Nat.cast_one,
    Nat.sub_self,pow_zero,mul_one]
  unfold sevenTranslatedShift sevenCentralRawSum sevenCentralShiftRest sevenCentralShiftConst
  linear_combination -a*r*(-(c+r))^(D+1-i)*hc

/-- The original signed row 40 correction isolates delta² exactly. -/
theorem sevenCentralRow40Formula (v:ℕ→ℝ) (c r:ℝ) (g:Polynomial ℝ)
    (hg:g.natDegree<22)
    (he : ∀ j : ℕ, 3 ≤ j → j < 22 → g.coeff j = (sevenTranslatedBlock 20 v 1 c 0).coeff j):
    (taylor (-r) g).coeff 20+462*r*(-c)=v 20-231*(-(c+r))^2+231*r^2:=by
  rw [sevenCentralTranslatedRow 20 20 3 v 1 c 0 r g (by decide) (by decide) hg he]
  have hh:sevenHigherRows 20 20=∅:=by
    ext j
    simp [sevenHigherRows]
    omega
  have hchoose:Nat.choose 22 20=231:=by decide +kernel
  norm_num [sevenCentralRawSum,sevenCentralShiftRest,sevenCentralShiftConst,hh,hchoose]
  ring

#print axioms sevenCentralTaylor_trim
#print axioms sevenCentralTranslatedRow
#print axioms sevenCentralRow40Formula
end
end ChapterSixVolume
end

-- SevenPhysicalDilation.lean
section
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def sevenRawCoeffList (y:ℕ → ℝ) (c γ Δ:ℝ) (j:ℕ):ℝ:=
  if j=44 then 1 else if j=43 then 0 else if j=42 then 22*c
  else if j=41 then γ else if j=39 then γ*20*c+Δ else y j

def sevenRawMonomial (y:ℕ → ℝ):Polynomial ℝ:=
  ∑ j∈Finset.range 45,C (y j)*X^j

private theorem sevenRawPairSum (f:ℕ → Polynomial ℝ) (n:ℕ):
    (∑ k∈Finset.range (2*n),f k)=
      (∑ i∈Finset.range n,f (2*i))+(∑ i∈Finset.range n,f (2*i+1)):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    simp only [show 2*(n+1)=2*n+1+1 by omega,
      Finset.sum_range_succ,ih]
    abel

theorem sevenRawPhysicalPolynomial_coeffList (y:ℕ → ℝ) (c γ Δ:ℝ):
    sevenRawPhysicalPolynomial y c γ Δ=sevenRawMonomial (sevenRawCoeffList y c γ Δ):=by
  let f:=fun j=>C (sevenRawCoeffList y c γ Δ j)*(X:Polynomial ℝ)^j
  change _=∑ j∈Finset.range (2*22+1),f j
  rw [Finset.sum_range_succ,sevenRawPairSum]
  have he:(∑ i∈Finset.range 22,f (2*i))=
      (∑ i∈Finset.range 21,C (y (2*i))*((X:Polynomial ℝ)^2)^i)+C (22*c)*(X^2)^21:=by
    change (∑ i∈Finset.range (21+1),f (2*i))=_
    rw [Finset.sum_range_succ]
    have hs:(∑ i∈Finset.range 21,f (2*i))=
        ∑ i∈Finset.range 21,C (y (2*i))*((X:Polynomial ℝ)^2)^i:=by
      apply Finset.sum_congr rfl
      intro i hi
      have hi':i<21:=Finset.mem_range.mp hi
      have h1:2*i≠44:=by omega
      have h2:2*i≠43:=by omega
      have h3:2*i≠42:=by omega
      have h4:2*i≠41:=by omega
      have h5:2*i≠39:=by omega
      simp only [f,sevenRawCoeffList,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,
        ite_eq_right h4,ite_eq_right h5,pow_mul]
    rw [hs]
    norm_num [f,sevenRawCoeffList,←pow_mul]
  have ho:(∑ i∈Finset.range 22,f (2*i+1))=
      X*((∑ i∈Finset.range 19,C (y (2*i+1))*((X:Polynomial ℝ)^2)^i)+
        C (γ*20*c+Δ)*(X^2)^19+C γ*(X^2)^20):=by
    change (∑ i∈Finset.range (19+1+1+1),f (2*i+1))=_
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
    have hs:(∑ i∈Finset.range 19,f (2*i+1))=
      X*(∑ i∈Finset.range 19,C (y (2*i+1))*((X:Polynomial ℝ)^2)^i):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi':i<19:=Finset.mem_range.mp hi
      have h1:2*i+1≠44:=by omega
      have h2:2*i+1≠43:=by omega
      have h3:2*i+1≠42:=by omega
      have h4:2*i+1≠41:=by omega
      have h5:2*i+1≠39:=by omega
      simp only [f,sevenRawCoeffList,ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,
        ite_eq_right h4,ite_eq_right h5,pow_add,pow_mul,pow_one]
      ring
    rw [hs]
    norm_num [f,sevenRawCoeffList,←pow_mul]
    ring
  rw [he,ho]
  unfold sevenRawPhysicalPolynomial
  norm_num [f,sevenRawCoeffList,←pow_mul]
  ring

/-- Exact weighted dilation of the complete raw 45 coefficient output,
including the four arbitrary lower coefficients. -/
theorem sevenRawMonomial_dilate (R:ℝ) (hR:R≠0) (y:ℕ → ℝ):
    R^44 • (sevenRawMonomial (fun j=>y j/R^(44-j))).comp (C R⁻¹*X)=
      sevenRawMonomial y:=by
  unfold sevenRawMonomial
  simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,smul_eq_C_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hle:j≤44:=by have :=Finset.mem_range.mp hj;omega
  have hp:R^(44-j)*R^j=R^44:=by rw [←pow_add,Nat.sub_add_cancel hle]
  have he:R^44*(y j/R^(44-j))*(R⁻¹)^j=y j:=by
    rw [inv_pow,←hp]
    field_simp [hR]
  rw [mul_pow,←C_pow]
  calc
    _=C (R^44*(y j/R^(44-j))*(R⁻¹)^j)*X^j:=by simp only [map_mul]; ring
    _=_:=by rw [he]

theorem sevenRawMonomial_computes_dilate (R:ℝ) (hR:R≠0) (y:ℕ→ℝ)
    (h:Computes (inputs ℝ) 7 (sevenRawMonomial (fun j=>y j/R^(44-j)))):
    Computes (inputs ℝ) 7 (sevenRawMonomial y):=by
  have hh:=(h.rescaleInput R⁻¹).scaleOutput (R^44)
  rw [sevenRawMonomial_dilate R hR y] at hh
  exact hh

#print axioms sevenRawPhysicalPolynomial_coeffList
#print axioms sevenRawMonomial_computes_dilate
end
end ChapterSixVolume
end

-- SevenCertifiedGoodVolume.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2100000

/-- On one true original unique anchor region, the good section consists
exactly of the complement of the actual certified failure and the null
high-coordinate axes. -/
theorem originalCertifiedGood_section (a:Fin 37) (b:Bool) (y:Fin 37→ℝ)
    (hy:y∈actualAnchorPartitionSet (a,b)) :
    (Prod.mk y) ⁻¹' originalCertifiedGood =
      (originalPhysicalFailureSet (physicalAnchorRadius a y) (physicalAnchorShift a b y)
        (physicalAnchorDirection a b y))ᶜ ∩
      {u:Fin 2→ℝ | u 0=0∨u 1=physicalAnchorShift a b y*u 0}ᶜ := by
  ext u
  constructor
  · intro h
    change (y,u)∈originalCertifiedGood at h
    obtain ⟨a',ha'⟩:=mem_iUnion.mp h
    obtain ⟨b',hb'⟩:=mem_iUnion.mp ha'
    have he : (a',b')=(a,b) := by
      by_contra hne
      exact Set.disjoint_left.mp (actualAnchorPartition_disjoint hne) hb'.1 hy
    have ha:a'=a:=congrArg (fun p:Fin 37×Bool=>p.1) he
    have hb:b'=b:=congrArg (fun p:Fin 37×Bool=>p.2) he
    subst a'
    subst b'
    exact hb'.2
  · intro h
    change (y,u)∈originalCertifiedGood
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨b,⟨hy,h.1,h.2⟩⟩⟩

/-- Exact probability mass of the complement of a good section equals
the actual certified failure indicator: both omitted high axes are null. -/
theorem originalCertifiedGood_compl_section_mass (a:Fin 37) (b:Bool) (y:Fin 37→ℝ)
    (hy:y∈actualAnchorPartitionSet (a,b)) :
    (cubeLaw (Fin 2)) ((Prod.mk y) ⁻¹' originalCertifiedGoodᶜ) =
      ∫⁻ u,certifiedPhysicalFailureTotal y u ∂cubeLaw (Fin 2) := by
  let R:=physicalAnchorRadius a y
  let c:=physicalAnchorShift a b y
  let z:=physicalAnchorDirection a b y
  let F:=originalPhysicalFailureSet R c z
  let Z : Set (Fin 2→ℝ):={u | u 0=0∨u 1=c*u 0}
  have he : (Prod.mk y) ⁻¹' originalCertifiedGoodᶜ = F∪Z := by
    rw [preimage_compl,originalCertifiedGood_section a b y hy]
    simp only [F,Z,R,c,z,compl_inter,compl_compl]
  have hZ:cubeLaw (Fin 2) Z=0:=sevenHighBoundary_null c
  have hu:cubeLaw (Fin 2) (F∪Z)=cubeLaw (Fin 2) F := by
    apply le_antisymm
    · have h := measure_union_le (μ:=cubeLaw (Fin 2)) F Z
      rw [hZ,add_zero] at h
      exact h
    · exact measure_mono subset_union_left
  rw [he,hu]
  simp_rw [certifiedPhysicalFailureTotal_eq a b y _ hy]
  change (cubeLaw (Fin 2)) F=∫⁻u, F.indicator (fun _=>1) u ∂cubeLaw (Fin 2)
  have hS : MeasurableSet F := by
    unfold F originalPhysicalFailureSet
    exact (sevenTKBad_measurable R c).diff (MeasurableSet.iUnion (fun n:Fin 24=>
      MeasurableSet.iUnion (fun k:Fin 288=>originalPhysicalCellGood_measurable R c z n.val k.val)))
  exact (lintegral_indicator_one (μ:=cubeLaw (Fin 2)) hS).symm

/-- The actual original physical certified measurable good region has
probability greater than .982722 in the literal 37×2 coefficient cube.
This theorem is unconditional; the physical circuit existence on this
good region is a separate semantic obligation. -/
theorem originalCertifiedGood_volume_strict :
    (982722/1000000:ℝ) < (((cubeLaw (Fin 37)).prod (cubeLaw (Fin 2))) originalCertifiedGood).toReal := by
  let μ:=cubeLaw (Fin 37)
  let ν:=cubeLaw (Fin 2)
  have hm : (μ.prod ν) originalCertifiedGoodᶜ=
      ∫⁻y,∫⁻u,certifiedPhysicalFailureTotal y u ∂ν ∂μ := by
    rw [Measure.prod_apply originalCertifiedGood_measurable.compl]
    apply lintegral_congr_ae
    filter_upwards [actualAnchorPartition_ae] with y hy
    obtain ⟨p,hp⟩:=mem_iUnion.mp hy
    exact originalCertifiedGood_compl_section_mass p.1 p.2 y hp
  have hlt : (μ.prod ν) originalCertifiedGoodᶜ < ENNReal.ofReal (17278/1000000:ℝ) := by
    rw [hm]
    exact certifiedPhysicalFailureTotal_probability_strict
  have hsum := measure_add_measure_compl (μ:=μ.prod ν) originalCertifiedGood_measurable
  rw [measure_univ] at hsum
  have h₁ : (μ.prod ν) originalCertifiedGood≠⊤ := measure_ne_top _ _
  have h₂ : (μ.prod ν) originalCertifiedGoodᶜ≠⊤ := measure_ne_top _ _
  have he := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add h₁ h₂,ENNReal.toReal_one] at he
  have ht := (ENNReal.toReal_lt_toReal h₂ ENNReal.ofReal_ne_top).mpr hlt
  rw [ENNReal.toReal_ofReal (by norm_num)] at ht
  change (982722/1000000:ℝ)<((μ.prod ν) originalCertifiedGood).toReal
  linarith only [he,ht]

#print axioms originalCertifiedGood_compl_section_mass
#print axioms originalCertifiedGood_volume_strict
end
end ChapterSixVolume
end

-- SevenCentralWindowActual.lean
section
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

theorem sevenTranslatedBlock_scalar (D:ℕ) (v:ℕ→ℝ) (a c ξ q:ℝ):
    sevenTranslatedBlock D (fun j=>q*v j) (q*a) c (q*ξ)=
      C q*sevenTranslatedBlock D v a c ξ:=by
  unfold sevenTranslatedBlock
  rw [mul_add,mul_add,Finset.mul_sum]
  have hs:(∑ l∈Finset.range (D+1),C (q*v l)*(X+C (-c))^l)=
      ∑ l∈Finset.range (D+1),C q*(C (v l)*(X+C (-c))^l):=by
    apply Finset.sum_congr rfl
    intro l _
    rw [←mul_assoc,←C_mul]
  rw [hs,←mul_assoc,←C_mul,←mul_assoc,←C_mul]
  have h:(q*a)*(D+2:ℕ)*c+q*ξ=q*(a*(D+2:ℕ)*c+ξ):=by ring
  rw [h]

def sevenCentralScaledEvenRaw (s:ℝ) (y:ℕ→ℝ) (j:ℕ):ℝ:=
  s^(44-2*j)*y (2*j)

def sevenCentralScaledOddRaw (s γ:ℝ) (y:ℕ→ℝ) (j:ℕ):ℝ:=
  s^(43-2*j)*y (2*j+1)/γ

theorem sevenCentralScaledEvenSlot (s c γ Δ:ℝ) (y:ℕ→ℝ) (j:ℕ) (hj:j≤20):
    sevenCentralSlotValue s (sevenPhysicalSlots y c γ Δ) (2*j)=
      (sevenTranslatedBlock 20 (sevenCentralScaledEvenRaw s y) 1 (c*s^2) 0).coeff j:=by
  have hlt:2*j<45:=by omega
  have hp:(2*j)%2=0:=by omega
  have hd:(2*j)/2=j:=by omega
  simp only [sevenCentralSlotValue,dite_eq_left hlt,sevenNormSlots,hp,ite_true,
    sevenPhysicalSlots,sevenPhysicalSlot,hd]
  rw [←pow_mul,show 2*(22-j)=44-2*j by omega,mul_comm]
  have h:=sevenTranslatedBlock_scale_coeff 20 j 44 (fun l=>y (2*l)) 1 c 0 s hj (by decide)
  change s^(44-2*j)*(sevenTranslatedBlock 20 (fun l=>y (2*l)) 1 c 0).coeff j=
      (sevenTranslatedBlock 20 (fun l=>s^(44-2*l)*y (2*l)) 1 (c*s^2) 0).coeff j
  simpa only [show 44-2*(20+2)=0 by decide,pow_zero,one_mul,mul_zero] using h

theorem sevenCentralScaledOddSlot (s c γ Δ:ℝ) (y:ℕ→ℝ) (j:ℕ) (hj:j≤18) (hγ:γ≠0):
    sevenCentralSlotValue s (sevenPhysicalSlots y c γ Δ) (2*j+1)=
      (sevenTranslatedBlock 18 (sevenCentralScaledOddRaw s γ y) (s^3) (c*s^2)
        ((Δ/γ)*s^5)).coeff j:=by
  have hlt:2*j+1<45:=by omega
  have hp:¬(2*j+1)%2=0:=by omega
  have hd:(2*j+1)/2=j:=by omega
  simp only [sevenCentralSlotValue,dite_eq_left hlt,sevenNormSlots,hp,ite_false,
    sevenPhysicalSlots,sevenPhysicalSlot,hd]
  rw [←pow_mul]
  have hpow:3+2*(20-j)=43-2*j:=by omega
  have hleft:s^3*((sevenPhysicalOddBlock y c γ Δ).coeff j/γ)*s^(2*(20-j))=
      (s^(43-2*j)*(sevenPhysicalOddBlock y c γ Δ).coeff j)/γ:=by
    rw [←hpow,pow_add]
    ring
  rw [hleft]
  have h:=sevenTranslatedBlock_scale_coeff 18 j 43 (fun l=>y (2*l+1)) γ c Δ s hj (by decide)
  rw [sevenPhysicalOddBlock]
  norm_num only [show 43-2*(18+2)=3 by decide,show 43-2*(18+1)=5 by decide] at h
  rw [h]
  have hsc:=sevenTranslatedBlock_scalar 18 (fun l=>s^(43-2*l)*y (2*l+1)) (s^3*γ)
    (c*s^2) (s^5*Δ) γ⁻¹
  have hv:(fun l=>γ⁻¹*(s^(43-2*l)*y (2*l+1)))=sevenCentralScaledOddRaw s γ y:=by
    funext l
    unfold sevenCentralScaledOddRaw
    ring
  have ha:γ⁻¹*(s^3*γ)=s^3:=by field_simp
  have hξ:γ⁻¹*(s^5*Δ)=(Δ/γ)*s^5:=by ring
  rw [hv,ha,hξ] at hsc
  rw [hsc,coeff_C_mul]
  ring

/-- Actual full even source with exactly the original low free entries
omitted only in the retained external list. -/
theorem sevenCentralEvenTarget_physicalCoeffs (s c γ Δ:ℝ) (y:ℕ→ℝ)
    (j:ℕ) (hlo:3≤j) (hhi:j<22):
    (sevenCentralEvenTarget s (sevenPhysicalSlots y c γ Δ)).coeff j=
      (sevenTranslatedBlock 20 (sevenCentralScaledEvenRaw s y) 1 (c*s^2) 0).coeff j:=by
  by_cases hj:j≤20
  · unfold sevenCentralEvenTarget
    rw [sevenCentralBlock_coeff,ite_eq_left (Finset.mem_Icc.mpr ⟨hlo,hj⟩)]
    exact sevenCentralScaledEvenSlot s c γ Δ y j hj
  · have h:j=21:=by omega
    subst j
    unfold sevenCentralEvenTarget
    rw [sevenCentralBlock_coeff,ite_eq_right (by decide)]
    rw [sevenTranslatedBlock_high_coeff 20 21 _ 1 (c*s^2) 0 (by decide)]
    norm_num
    ring

theorem sevenCentralOddTarget_physicalCoeffs (s c γ Δ:ℝ) (y:ℕ→ℝ)
    (hγ:γ≠0) (j:ℕ) (hlo:1≤j) (hhi:j<20):
    (sevenCentralOddTarget s (sevenPhysicalSlots y c γ Δ)).coeff j=
      (sevenTranslatedBlock 18 (sevenCentralScaledOddRaw s γ y) (s^3) (c*s^2)
        ((Δ/γ)*s^5)).coeff j:=by
  by_cases hj:j≤18
  · unfold sevenCentralOddTarget
    rw [sevenCentralBlock_coeff,ite_eq_left (Finset.mem_Icc.mpr ⟨hlo,hj.trans (by decide)⟩)]
    exact sevenCentralScaledOddSlot s c γ Δ y j hj hγ
  · have h:j=19:=by omega
    subst j
    rw [sevenCentralOddTarget_xi s (Δ/γ) _ (sevenPhysicalSlots_top y c γ Δ hγ).2.2.2.2]
    rw [sevenTranslatedBlock_high_coeff 18 19 _ (s^3) (c*s^2) ((Δ/γ)*s^5) (by decide)]
    norm_num
    ring

#print axioms sevenCentralEvenTarget_physicalCoeffs
#print axioms sevenCentralOddTarget_physicalCoeffs
end
end ChapterSixVolume
end
