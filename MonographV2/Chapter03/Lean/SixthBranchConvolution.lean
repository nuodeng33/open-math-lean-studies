import SixthBranchTrim

/-! Verify only the high part of a monic product. The unused low
coefficients of a remainder need not appear in any literal table. -/
namespace MF25.ReflectionSixthPacket.Source.Calc
open RatJet MultiplicationBudget MultiplicationBudget.BRowBridge
open MultiplicationBudget.OrderedB Polynomial
set_option maxHeartbeats 1400000
set_option maxRecDepth 28000

abbrev ArrayP := List RP

def bounded (p : ArrayP) := p.all profile

def conv (n : ℕ) (q h : ArrayP) (i : ℕ) : ℕ → RP
  | 0 => []
  | j+1 => mergeRat (conv n q h i j) (mul n (q.getD j []) (h.getD (i-j) []))

def prod (n : ℕ) (q h : ArrayP) (i : ℕ) := conv n q h i (i+1)

def diff (n : ℕ) (p q h : ArrayP) (i : ℕ) := mergeRat (p.getD i []) (negRat (prod n q h i))

def check (n m : ℕ) (p q h : ArrayP) :=
  (List.range (max p.length (q.length+h.length))).all fun i =>
    Nat.blt i m || decide (prod n q h i = p.getD i [])

def top (q : ArrayP) (m : ℕ) : Prop :=
  q.length≤m+1 ∧ q.getD m []=const 1 ∧ q.getD (m-1) []=[]

instance (q : ArrayP) (m : ℕ) : Decidable (top q m) := by unfold top;infer_instance

theorem bounded_get {p : ArrayP} (h : bounded p=true) (i : ℕ) : profile (p.getD i [])=true := by
  by_cases hi : i<p.length
  · apply List.all_eq_true.mp h
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [List.getD_eq_default _ _ (by omega)]
  rfl

variable {A : Type} [CommRing A] [Algebra ℚ A]
noncomputable section

def poly (x : ℕ → A) (p : ArrayP) := slotPoly (p.map (value x))

theorem coeff (x : ℕ → A) (p : ArrayP) (i : ℕ) :
    (poly x p).coeff i=value x (p.getD i []) := by
  rw [poly,slotPoly_coeff]
  exact List.getD_map (l:=p) (d:=[]) (value x)

theorem value_conv (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0)
    {q h : ArrayP} (hq : bounded q=true) (hh : bounded h=true) (i : ℕ) : ∀ k,
    value x (conv n q h i k)=∑ j ∈ Finset.range k,
      (poly x q).coeff j * (poly x h).coeff (i-j)
  | 0 => by rw [Finset.sum_range_zero];rfl
  | k+1 => by
    rw [conv,value_add,value_mul x hn _ _ (bounded_get hq _) (bounded_get hh _),
      value_conv x hn hq hh i k,Finset.sum_range_succ,coeff,coeff]

theorem value_prod (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0)
    {q h : ArrayP} (hq : bounded q=true) (hh : bounded h=true) (i : ℕ) :
    value x (prod n q h i)=(poly x q*poly x h).coeff i := by
  rw [prod,value_conv x hn hq hh,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem value_diff (x : ℕ → A) {n : ℕ} (hn : x 0^(n+1)=0) (p : ArrayP)
    {q h : ArrayP} (hq : bounded q=true) (hh : bounded h=true) (i : ℕ) :
    value x (diff n p q h i)=(poly x p-poly x q*poly x h).coeff i := by
  rw [diff,value_add,value_neg,value_prod x hn hq hh,coeff_sub,coeff,sub_eq_add_neg]

theorem check_coeff (x : ℕ → A) {n m : ℕ} (hn : x 0^(n+1)=0)
    {p q h : ArrayP} (hq : bounded q=true) (hh : bounded h=true)
    (ok : check n m p q h=true) (i : ℕ) (hi : m ≤ i) :
    (poly x p-poly x q*poly x h).coeff i=0 := by
  rw [coeff_sub]
  apply sub_eq_zero.mpr
  by_cases le : i<max p.length (q.length+h.length)
  · have H := List.all_eq_true.mp ok i (List.mem_range.mpr le)
    have r : Nat.blt i m=false := by
      apply Bool.eq_false_iff.mpr
      intro w
      rw [Nat.blt_eq] at w
      omega
    simp only [r,Bool.false_or,decide_eq_true_eq] at H
    rw [←value_prod x hn hq hh,H,coeff]
  · rw [coeff,List.getD_eq_default _ _ (show p.length ≤ i by omega),
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hz : value x []=0 := rfl
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hji := Finset.mem_range.mp hj
    rw [coeff,coeff]
    by_cases a : q.length≤j
    · rw [List.getD_eq_default _ _ a,hz,zero_mul]
    · rw [List.getD_eq_default _ _ (show h.length ≤ i-j by omega),hz,mul_zero]

variable [Nontrivial A]

theorem centered (x : ℕ → A) {q : ArrayP} {m : ℕ} (hm : 0<m) (hq : top q m) :
    Centered (poly x q) m := by
  refine slotPoly_centered _ m hm (by rw [List.length_map];exact hq.1) ?_ ?_
  · change (q.map (value x)).getD m (value x [])=_
    rw [List.getD_map,hq.2.1,value_const,map_one]
  · change (q.map (value x)).getD (m-1) (value x [])=_
    rw [List.getD_map,hq.2.2]
    rfl

theorem division (x : ℕ → A) {n m : ℕ} (hn : x 0^(n+1)=0)
    {p q h : ArrayP} (hm : 0<m) (ht : top q m)
    (hq : bounded q=true) (hh : bounded h=true) (ok : check n m p q h=true) :
    poly x p /ₘ poly x q=poly x h ∧
    poly x p %ₘ poly x q=poly x p-poly x q*poly x h := by
  let r := poly x p-poly x q*poly x h
  have hc := centered x hm ht
  have hr : r.natDegree≤m-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    exact fun i hi => check_coeff x hn hq hh ok i (by omega)
  have hg : r.degree<(poly x q).degree := by
    rw [degree_eq_natDegree hc.monic.ne_zero,hc.degree]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show r.natDegree < m by omega))
  exact div_modByMonic_unique (poly x h) r hc.monic ⟨sub_add_cancel _ _,hg⟩

#print axioms value_prod
#print axioms value_diff
#print axioms centered
#print axioms division
end
end MF25.ReflectionSixthPacket.Source.Calc
