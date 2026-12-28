module
public import Ch6Upper.Ch6SevenFlagPaidSquare
public import KhanSieve.RepeatBoundActualCore

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds

noncomputable section
variable {K : Type} [Field K] [CharZero K]
  {V : Space K} {D : Finset ℕ} {s : Finset K} {Q A : K[X]}

omit [CharZero K] in
theorem lower_four_coordinates
    (piv : Pivots V ({0,1,2,4,8,16}:Finset ℕ))
    (hQ : Q∈V) (hq : Q.Monic) (hdQ : Q.natDegree=4)
    {p : K[X]} (hp : p∈V) (hdeg : p.natDegree<8) :
    ∃ u : Fin 4→K, p=fourLow Q u := by
  classical
  have hp4 : p.natDegree≤4 := by
    by_cases hzero : p=0
    · simp [hzero]
    have h := piv.mem hp hzero
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  let v := p-p.coeff 4 • Q
  have hv : v∈V := V.sub_mem hp (V.smul_mem _ hQ)
  have hQ4 : Q.coeff 4=1 := hdQ ▸ hq.coeff_natDegree
  have hv4 : v.natDegree≤3 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases he : j=4
    · subst j
      simp [v,smul_eq_C_mul,coeff_C_mul,hQ4]
    have hgt : 4<j := by omega
    simp [v,smul_eq_C_mul,coeff_C_mul,coeff_eq_zero_of_natDegree_lt (hp4.trans_lt hgt),
      coeff_eq_zero_of_natDegree_lt (hdQ ▸ hgt : Q.natDegree<j)]
  have hv2 : v.natDegree≤2 := by
    by_cases hz : v=0
    · simp [hz]
    have h := piv.mem hv hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    omega
  have ev : v=C (v.coeff 0)+C (v.coeff 1)*X+C (v.coeff 2)*X^2 := by
    ext j
    by_cases hj : j<3
    · interval_cases j <;> simp
    · have ht : v.natDegree<j := by omega
      have h0 : j≠0 := by omega
      have h1 : j≠1 := by omega
      have h2 : j≠2 := by omega
      simp only [coeff_eq_zero_of_natDegree_lt ht,coeff_add,coeff_C,coeff_C_mul,coeff_X,coeff_X_pow,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,mul_zero,add_zero]
  refine ⟨![v.coeff 0,v.coeff 1,v.coeff 2,p.coeff 4],?_⟩
  change p = C (v.coeff 0)+C (v.coeff 1)*X+C (v.coeff 2)*X^2+C (p.coeff 4)*Q
  rw [←ev]
  simp [v,smul_eq_C_mul]

omit [CharZero K] in
theorem monic_eight_coordinates
    (piv : Pivots V ({0,1,2,4,8,16}:Finset ℕ))
    (hQ : Q∈V) (hq : Q.Monic) (hdQ : Q.natDegree=4)
    (hA : A∈V) (ha : A.Monic) (hdA : A.natDegree=8)
    {p : K[X]} (hp : p∈V) (hm : p.Monic) (hd : p.natDegree=8) :
    ∃ u : Fin 4→K, p=A+fourLow Q u := by
  have hlow := KhanSieve.monic_difference hm ha hd hdA (by decide)
  obtain ⟨u,hu⟩ := lower_four_coordinates piv hQ hq hdQ (V.sub_mem hp hA) hlow
  exact ⟨u,by linear_combination hu⟩

omit [CharZero K] in
theorem monic_four_coordinates
    (piv : Pivots V ({0,1,2,4,8,16}:Finset ℕ))
    (hQ : Q∈V) (hq : Q.Monic) (hdQ : Q.natDegree=4)
    {p : K[X]} (hp : p∈V) (hm : p.Monic) (hd : p.natDegree=4) :
    ∃ u : Fin 4→K, p=fourLow Q u ∧ u 3=1 := by
  obtain ⟨u,hu⟩ := lower_four_coordinates piv hQ hq hdQ hp (show p.natDegree<8 by omega)
  have hc := congrArg (fun p : K[X]=>p.coeff 4) hu
  have hp4 : p.coeff 4=1 := hd ▸ hm.coeff_natDegree
  have hQ4 : Q.coeff 4=1 := hdQ ▸ hq.coeff_natDegree
  rw [hp4] at hc
  simp [fourLow,coeff_C_mul,hQ4] at hc
  exact ⟨u,hu,hc.symm⟩

/-- Echelon coordinates already paid in the old space require no
additional parameters. -/
theorem pivot_row_known (df : Defined (generated s) V) (piv : Pivots V D)
    {p : K[X]} (hp : p∈V) (hm : p.Monic)
    (hzero : ∀ j∈D, j≠p.natDegree → p.coeff j=0) : Over (generated s) p := by
  apply df.known piv hp
  intro j hj _
  by_cases he : j=p.natDegree
  · subst j
    rw [hm.coeff_natDegree]
    exact (generated s).one_mem
  rw [hzero j hj he]
  exact (generated s).zero_mem

theorem paidSix_known (hQ : Over (generated s) Q) (hA : Over (generated s) A) :
    ∀ i, Over (generated s) (paidSix Q A i) := by
  have hX : Over (generated s) (X:K[X]) := by
    intro n
    rw [coeff_X]
    split <;> simp
  have h2 : Over (generated s) ((X:K[X])^2) := by
    rw [pow_two]
    exact hX.mul hX
  have h3 : Over (generated s) ((X:K[X])^3) := by
    rw [pow_succ]
    exact h2.mul hX
  intro i
  fin_cases i
  · exact hA.mul hX
  · exact hA.mul h2
  · exact hA.mul hQ
  · exact h3
  · exact hX.mul hQ
  · exact h2.mul hQ

/-- Actual loss-three payment in the exceptional branch, with the
true earlier normalized quartic product and paid square explicitly
identified. The consumer must extract them from the actual history. -/
theorem exceptional_payment (df : Defined (generated s) V)
    (piv : Pivots V ({0,1,2,4,8,16}:Finset ℕ))
    (h1 : (1:K[X])∈V) (hX : (X:K[X])∈V) (h2 : (X^2:K[X])∈V)
    (hQ : Q∈V) (hq : Q.Monic) (hdQ : Q.natDegree=4)
    (hQzero : ∀ j∈({0,1,2,4,8,16}:Finset ℕ),j≠4→Q.coeff j=0)
    (hA : A∈V) (ha : A.Monic) (hdA : A.natDegree=8)
    (hAzero : ∀ j∈({0,1,2,4,8,16}:Finset ℕ),j≠8→A.coeff j=0)
    (t : K) (hQt : Q=X^4+C t*X^3)
    (f4 g4 v : K[X]) (hf4 : f4∈V) (hg4 : g4∈V) (hv : v∈V)
    (hmf4 : f4.Monic) (hmg4 : g4.Monic)
    (hdf4 : f4.natDegree=4) (hdg4 : g4.natDegree=4) (hpaid : f4*g4=A+v)
    (F G f g : K[X]) (hF : F∈V) (hG : G∈V) (hf : f∈V) (hg : g∈V)
    (hmF : F.Monic) (hmG : G.Monic) (hmf : f.Monic) (hmg : g.Monic)
    (hdF : F.natDegree=8) (hdG : G.natDegree=8)
    (hdf : f.natDegree=8) (hdg : g.natDegree=8)
    (hold : F*G∈V) (hfresh : f*g∉V) :
    ∃ T : Finset K, T.card+3≤s.card+8 ∧ Defined (generated T) (adjoin V (f*g)) := by
  obtain ⟨U,hU,eU⟩ := monic_four_coordinates piv hQ hq hdQ hf4 hmf4 hdf4
  obtain ⟨W,hW,eW⟩ := monic_four_coordinates piv hQ hq hdQ hg4 hmg4 hdg4
  obtain ⟨u,hu⟩ := monic_eight_coordinates piv hQ hq hdQ hA ha hdA hf hmf hdf
  obtain ⟨w,hw⟩ := monic_eight_coordinates piv hQ hq hdQ hA ha hdA hg hmg hdg
  obtain ⟨u',hu'⟩ := monic_eight_coordinates piv hQ hq hdQ hA ha hdA hF hmF hdF
  obtain ⟨w',hw'⟩ := monic_eight_coordinates piv hQ hq hdQ hA ha hdA hG hmG hdG
  have hQk := pivot_row_known df piv hQ hq (by simpa [hdQ] using hQzero)
  have hAk := pivot_row_known df piv hA ha (by simpa [hdA] using hAzero)
  rw [hU,hW] at hpaid
  have hh : (A+fourLow Q u')*(A+fourLow Q w')=F*G := by rw [←hu',←hw']
  obtain ⟨b,hb,c,he⟩ := paid_square_six h1 hX h2 hQ hA hQt U W eU eW v hv hpaid
    (F*G) hold u w u' w' hh
  rw [←hu,←hw] at he
  obtain ⟨T,hT,hdef⟩ := record_six_direction df hb hfresh (paidSix Q A)
    (paidSix_known hQk hAk) c he
  exact ⟨T,by omega,hdef⟩

#print axioms lower_four_coordinates
#print axioms exceptional_payment
end
end MF25.SevenFlag
