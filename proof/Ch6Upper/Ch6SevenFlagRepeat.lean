module
public import Ch6Upper.Ch6SevenFlagSieve
public import KhanSieve.RepeatBoundActualCore

@[expose] public section

/-! Necessary geometric inequalities for a previously paid pair in the
original degree-history sieve.  These refer to actual monic factors and
an actual reduced new pivot, not solely to an integer history. -/
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds
noncomputable section
variable {K : Type} [Field K] {V : Space K} {D : Finset ℕ}

theorem pivot_le_pred (D : Finset ℕ) {j a : ℕ} (hj : j∈D) (hl : j<a) :
    j ≤ pred D a :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨hj,hl⟩)

theorem monic_low_diff (piv : Pivots V D) {f F : K[X]}
    (hf : f∈V) (hF : F∈V) (mf : f.Monic) (mF : F.Monic)
    {a : ℕ} (df : f.natDegree=a) (dF : F.natDegree=a) (ha : 0<a) :
    (f-F).natDegree ≤ pred D a := by
  by_cases he : f-F=0
  · simp [he]
  exact pivot_le_pred _ (piv.mem (V.sub_mem hf hF) he)
    (KhanSieve.monic_difference mf mF df dF ha)

theorem new_pivot_eq_if_missing (piv : Pivots V D) {u p : K[X]}
    (hz : u.natDegree∉D) (hp : p∈adjoin V u) (hout : p∉V)
    (hmissing : p.natDegree∉D) :
    p.natDegree = u.natDegree := by
  obtain ⟨v,hv,c,rfl⟩ := split_mem hp
  have hc : c≠0 := fun he => hout (by simpa [he] using hv)
  have he := natDegree_smul u hc
  by_cases hv0 : v=0
  · rw [hv0,zero_add,he]
  have hd : v.natDegree≠(c • u).natDegree :=
    fun h => hz ((h.trans he) ▸ piv.mem hv hv0)
  rcases lt_or_gt_of_ne hd with ht|ht
  · rw [natDegree_add_eq_right_of_natDegree_lt ht,he]
  · exact (hmissing ((natDegree_add_eq_left_of_natDegree_lt ht).symm ▸ piv.mem hv hv0)).elim

theorem repeated_pair_difference (piv : Pivots V D) {f g F G : K[X]}
    (hf : Clean V f) (hg : Clean V g) (hF : F∈V) (hG : G∈V)
    (mF : F.Monic) (mG : G.Monic) (dF : F.natDegree=f.natDegree)
    (dG : G.natDegree=g.natDegree) :
    (f*g-F*G).natDegree ≤
      max (f.natDegree+pred D g.natDegree) (g.natDegree+pred D f.natDegree) := by
  have hl := monic_low_diff piv hf.mem hF hf.normal mF rfl dF hf.positive
  have hr := monic_low_diff piv hg.mem hG hg.normal mG rfl dG hg.positive
  rw [show f*g-F*G=(f-F)*g+F*(g-G) by ring]
  apply (natDegree_add_le ..).trans
  have h1 : ((f-F)*g).natDegree ≤ g.natDegree+pred D f.natDegree :=
    natDegree_mul_le.trans (by omega)
  have h2 : (F*(g-G)).natDegree ≤ f.natDegree+pred D g.natDegree :=
    natDegree_mul_le.trans (by omega)
  exact max_le (h1.trans (le_max_right _ _)) (h2.trans (le_max_left _ _))

/-- Original new-pivot bound at the fixed-universe Pivots interface. -/
theorem actual_new_pivot_le (piv : Pivots V D) {u p : K[X]}
    (hz : u.natDegree∉D) (hp : p∈adjoin V u) (hout : p∉V) :
    u.natDegree ≤ p.natDegree := by
  obtain ⟨v,hv,c,rfl⟩ := split_mem hp
  have hc : c≠0 := fun h => hout (by simpa [h] using hv)
  have e := natDegree_smul u hc
  by_cases hv0 : v=0
  · rw [hv0,zero_add,e]
  have ne : v.natDegree ≠ (c • u).natDegree :=
    fun h => hz ((h.trans e) ▸ piv.mem hv hv0)
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [natDegree_add_eq_right_of_natDegree_lt lt,e]
  rw [natDegree_add_eq_left_of_natDegree_lt gt]
  exact e.symm.trans_le gt.le

theorem paid_pair_bound (piv : Pivots V D) {f g F G w : K[X]}
    (hf : Clean V f) (hg : Clean V g) (hF : F∈V) (hG : G∈V)
    (mF : F.Monic) (mG : G.Monic) (dF : F.natDegree=f.natDegree)
    (dG : G.natDegree=g.natDegree) (paid : F*G∈V) (fresh : f*g∉V)
    (hw : w∈V) (hz : (f*g-w).natDegree∉D) :
    (f*g-w).natDegree≤max (f.natDegree+pred D g.natDegree)
      (g.natDegree+pred D f.natDegree) := by
  have hm : f*g-F*G ∈ adjoin V (f*g-w) := by
    rw [← adjoin_sub (f*g) hw]
    exact (adjoin V (f*g)).sub_mem (new_mem _ _) (old_mem paid)
  have ho : f*g-F*G∉V := fun h => fresh (by simpa using V.add_mem h paid)
  exact (actual_new_pivot_le piv hz hm ho).trans
    (repeated_pair_difference piv hf hg hF hG mF mG dF dG)

theorem second_maximum_no_middle (D : Finset ℕ) {a : ℕ}
    (ha : 0<a) (h2 : 2*a∈D) (hsec : pred D (D.sup id)=a)
    {j : ℕ} (hj : j∈D) : a<j → j=2*a := by
  have aux (k : ℕ) (hk : k∈D) (ht : a<k) : k=D.sup id := by
    have hle : k≤D.sup id := Finset.le_sup (f := id) hk
    rcases hle.eq_or_lt with h|h
    · exact h
    · have hp := pivot_le_pred D hk h
      rw [hsec] at hp
      omega
  have htop := aux (2*a) h2 (by omega)
  intro h
  exact (aux j hj h).trans htop.symm

/-- Original extra test for a repeated equal-headed pair when its input
degree is the second largest pivot.  The lower pivot is a true old degree,
even if the current product's raw degree has been canceled. -/
theorem paid_equal_second_pivot (piv : Pivots V D) {f g F G w : K[X]}
    (hf : Clean V f) (hg : Clean V g) (hF : F∈V) (hG : G∈V)
    (mF : F.Monic) (mG : G.Monic) {a : ℕ}
    (df : f.natDegree=a) (dg : g.natDegree=a)
    (dF : F.natDegree=a) (dG : G.natDegree=a)
    (paid : F*G∈V) (fresh : f*g∉V)
    (hw : w∈V) (hz : (f*g-w).natDegree∉D)
    (h2 : 2*a∈D) (hsec : pred D (D.sup id)=a)
    (hbig : max a (2*pred D a)<(f*g-w).natDegree) :
    (f*g-w).natDegree-a∈D := by
  let z := (f*g-w).natDegree
  let P := f*g-F*G
  have ha : 0<a := df ▸ hf.positive
  have hlow := repeated_pair_difference piv hf hg hF hG mF mG
    (dF.trans df.symm) (dG.trans dg.symm)
  rw [df,dg,max_self] at hlow
  change P.natDegree≤a+pred D a at hlow
  have hpred : pred D a<a := by
    unfold pred
    apply (Finset.sup_lt_iff (show (⊥:ℕ)<a from ha)).mpr
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hm : P ∈ adjoin V (f*g-w) := by
    rw [← adjoin_sub (f*g) hw]
    exact (adjoin V (f*g)).sub_mem (new_mem _ _) (old_mem paid)
  have hPout : P∉V := fun h => fresh (by simpa [P] using V.add_mem h paid)
  have hzle : z≤P.natDegree := actual_new_pivot_le piv hz hm hPout
  have hmissing : P.natDegree∉D := by
    intro h
    have hzgt : a<z := (le_max_left _ _).trans_lt hbig
    have he := second_maximum_no_middle D ha h2 hsec h (hzgt.trans_le hzle)
    omega
  have hEq : P.natDegree=z := new_pivot_eq_if_missing piv hz hm hPout hmissing
  let U := f-F
  let W := g-F
  let L := G-F
  let S := U+W-L
  have hU := monic_low_diff piv hf.mem hF hf.normal mF df dF ha
  have hW := monic_low_diff piv hg.mem hF hg.normal mF dg dF ha
  have hL := monic_low_diff piv hG hF mG mF dG dF ha
  have hS : S∈V := V.sub_mem (V.add_mem (V.sub_mem hf.mem hF) (V.sub_mem hg.mem hF))
    (V.sub_mem hG hF)
  have hprod : (U*W).natDegree≤2*pred D a := natDegree_mul_le.trans (by
    dsimp [U,W]; omega)
  have he : P=F*S+U*W := by dsimp [P,S,U,W,L]; ring
  have hbig' : (U*W).natDegree<z := hprod.trans_lt
    ((le_max_right _ _).trans_lt hbig)
  have hS0 : S≠0 := by
    intro hs
    rw [he,hs,mul_zero,zero_add] at hEq
    omega
  have htop : (F*S).natDegree=z := by
    have hbound := natDegree_add_le (F*S) (U*W)
    rw [← he,hEq] at hbound
    have hlt : (U*W).natDegree<(F*S).natDegree := by omega
    rw [he,natDegree_add_eq_left_of_natDegree_lt hlt] at hEq
    exact hEq
  rw [natDegree_mul mF.ne_zero hS0,dF] at htop
  have hmem := piv.mem hS hS0
  have hz' : z-a = S.natDegree := by omega
  exact hz'.symm ▸ hmem

#print axioms paid_pair_bound
#print axioms paid_equal_second_pivot
end
end MF25.SevenFlag
