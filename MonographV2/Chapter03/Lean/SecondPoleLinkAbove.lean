import SecondGradeDivision
import BRowSectionUnique
import Mathlib.Algebra.Polynomial.OfFn

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB BRowBridge
noncomputable section
set_option maxHeartbeats 1100000

variable {R : Type} [CommRing R] (g : Grade R)

def Above (p : R[X]) (k : ℕ) : Prop := ∀ i : ℕ, k ≤ i → g.pure i (p.coeff i)

variable {g} {p q : R[X]} {k d : ℕ}

theorem Above.lower (h : Above g p (k+1)) (hk : g.pure k (p.coeff k)) : Above g p k := by
  intro i hi
  rcases hi.eq_or_lt with rfl | hlt
  · exact hk
  exact h i hlt

theorem Above.weaken (h : Above g p k) {j : ℕ} (hj : k≤j) : Above g p j :=
  fun i hi => h i (hj.trans hi)

theorem Above.product (h : Above g p k) (hq : g.Good q) (hd : q.natDegree≤d) :
    Above g (q*p) (k+d) := by
  intro i hi
  rw [coeff_mul]
  refine g.sum i _ _ ?_
  intro j hj
  have he : j.1+j.2=i := Finset.mem_antidiagonal.mp hj
  by_cases hx : d<j.1
  · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hx),zero_mul]
    exact g.zero i
  exact he ▸ g.mul (hq j.1) (h j.2 (by omega))

variable [Nontrivial R]

/-- The coefficient data in a subfield need only be known down to
the required offset, even for two consecutive monic divisions. -/
theorem Above.quotient (h : Above g p (k+d)) (hq : g.Good q) (hc : Centered q d)
    (hd : 0<d) (h₄ : d%4=0) : Above g (p/ₘq) k := by
  classical
  let f : Fin (k+d) → R := fun i => p.coeff i.val
  let r := Polynomial.ofFn (k+d) f
  have hr : r.natDegree<k+d := ofFn_natDegree_lt (by omega) f
  have hp : g.Good (p-r) := by
    intro j
    rw [coeff_sub]
    by_cases hj : j<k+d
    · have he : r.coeff j=p.coeff j := ofFn_coeff_eq_val_of_lt f hj
      rw [he,sub_self];exact g.zero j
    rw [coeff_eq_zero_of_natDegree_lt (hr.trans_le (by omega : k+d≤j)),sub_zero]
    exact h j (by omega)
  have hu := (g.good_div_mod _ _ hp hq hc.monic (by rw [hc.degree,h₄])).1
  intro i hi
  have hx : (r/ₘq).coeff i=0 := by
    by_cases hk : k=0
    · rw [hk] at hr
      rw [(divByMonic_eq_zero_iff hc.monic).mpr
        (degree_lt_of_bound le_rfl hc.monic hc.degree (by omega : r.natDegree<d)),coeff_zero]
    apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic _ hc.monic,hc.degree]
    omega
  have ht := hu i
  rw [sub_divByMonic,coeff_sub,hx,sub_zero] at ht
  exact ht

theorem Above.recover (h : Above g (p/ₘq) k) (hq : g.Good q) (hc : Centered q d)
    (hd : 0<d) : Above g p (k+d) := by
  have hh := h.product hq hc.degree.le
  intro i hi
  have hr : (p%ₘq).coeff i=0 := coeff_eq_zero_of_natDegree_lt
    ((rem_bound hc.monic hc.degree hd).trans_le (by omega : d ≤ i))
  have hp : p%ₘq+q*(p/ₘq)=p := modByMonic_add_div p q
  have hs := congrArg (fun t : R[X] => t.coeff i) hp
  change (p%ₘq+q*(p/ₘq)).coeff i=p.coeff i at hs
  rw [coeff_add,hr,zero_add] at hs
  rw [←hs]
  exact hh i hi

theorem Above.quotient_whole (h : Above g p d) (hq : g.Good q) (hc : Centered q d)
    (hd : 0<d) (h₄ : d%4=0) : g.Good (p/ₘq) :=
  fun j => Above.quotient (k:=0) (by rw [zero_add];exact h) hq hc hd h₄ j (Nat.zero_le j)

theorem Above.v (h : Above g p 24) (hq : g.Good q) (hc : Centered q 12) :
    g.Good (vOf p q) :=
  (h.quotient (k:=12) hq hc (by decide) (by decide)).quotient_whole hq hc (by decide) (by decide)

theorem Above.l (h : Above g p 24) (hy : Centered p 32) (hq : g.Good q) (hc : Centered q 12) :
    g.Good (lOf p q) :=
  (g.good_div_mod _ _ hq (h.v hq hc) (v_top hy hc).monic
    (by rw [(v_top hy hc).degree])).2

theorem Above.pCoeff (h : Above g p (k+12)) (hk : k≤12) (hq : g.Good q) (hc : Centered q 12) :
    g.pure k ((pOf p q).coeff k) := by
  have hv := h.weaken (show k+12≤24 by omega)
  have hp := h.quotient hq hc (by decide) (by decide) k le_rfl
  have hh : pOf p q+q*vOf p q=p/ₘq := modByMonic_add_div _ _
  have he := congrArg (fun t : R[X] => t.coeff k) hh
  change (pOf p q+q*vOf p q).coeff k=(p/ₘq).coeff k at he
  rw [coeff_add] at he
  rw [←he] at hp
  have ht := g.add hp (g.neg (g.good_mul hq (hv.v hq hc) k))
  rwa [add_neg_cancel_right] at ht

#print axioms Above
#print axioms Above.quotient
#print axioms Above.recover
#print axioms Above.pCoeff

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
