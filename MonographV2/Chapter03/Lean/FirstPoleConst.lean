import FirstPoleReadout

/-! Recover the low constant residual and the divided linear coefficient
from the highest two remainder equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 21000

variable {K : Type} [Field K] {A : ValuationSubring K}
  [CharZero (ResidueField A)] {τ : K} {D : IntermediateField ℚ (ResidueField A)}

theorem half_known {i : ℕ} {x : K} (hτ : τ ≠ 0)
    (hx : (parityGrade A.valuation (A.valuation τ)).pure i x)
    (h : known A τ D i (2*x)) : known A τ D i x := by
  have hh := h.2
  rw [two_mul,layer_add hτ hx hx,←two_mul] at hh
  have q : (2:ResidueField A) ∈ D := by
    rw [show (2:ResidueField A)=1+1 by ring]
    exact D.add_mem D.one_mem D.one_mem
  have m := D.div_mem hh q
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ResidueField A)≠0)] at m
  exact ⟨hx,m⟩

theorem odd_coordinate (hτ : τ≠0) (hs : A.valuation τ<1)
    {h e r : K} (hh : known A τ D 0 h) (he : known A τ D 11 e)
    (hr : A.valuation r ≤ A.valuation τ) (q : A.valuation (h*e+2*r)<A.valuation τ) :
    known A τ D 1 r := by
  let g := parityGrade A.valuation (A.valuation τ)
  have a : known A τ D 1 (h*e) := (hh.mul hτ hs he).cast (by decide)
  have b : g.pure 1 r := ⟨hr.trans hs.le,fun _ => hr⟩
  have b2 : g.pure 1 (2*r) := by rw [two_mul];exact g.add b b
  have z := layer_add hτ a.1 b2
  rw [view_vanish hτ q (by decide)] at z
  refine half_known hτ b ⟨b2,?_⟩
  rw [eq_neg_of_add_eq_zero_right z.symm]
  exact D.neg_mem a.2

theorem even_coordinate (hτ : τ≠0) {d p : K}
    (hd : A.valuation d ≤ 1) (hp : known A τ D 8 p) (q : A.valuation (2*d-p)<1) :
    known A τ D 0 d := by
  let g := parityGrade A.valuation (A.valuation τ)
  have a : known A τ D 0 p := hp.cast (by decide)
  have b : g.pure 0 d := ⟨hd,fun h => False.elim (by omega)⟩
  have b2 : g.pure 0 (2*d) := by rw [two_mul];exact g.add b b
  refine half_known hτ b ⟨b2,?_⟩
  rw [layer_even _ _ (by decide),(red_congr b2.1 a.1.1).mpr q]
  simpa only [layer_even _ _ (by decide : (0:ℕ)%2=0)] using a.2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem row_limits (T V W L P O : K[X]) (t c s r h : K)
    {u : Γ} (up : 0 < u) (us : u < 1)
    (hT : (parityGrade v u).Good T) (hV : (parityGrade v u).Good V)
    (hW : (parityGrade v u).Good W) (hL : (parityGrade v u).Good L)
    (hP : (parityGrade v u).Good P) (ho : (parityGrade v u).Good O)
    (ht : v t≤1) (hk : 2*h=W.coeff 2)
    (hd : v (c-h*s)≤1) (hr : v r≤u) (hs : 1 < v s)
    (a : let e:=P.coeff 11
         0=O.coeff 11-t*(P.coeff 7-e*V.coeff 4)+s*e*W.coeff 2-c*e+2*s*r)
    (b : let e:=P.coeff 11
         0=O.coeff 10-t^2*L.coeff 6+2*c*s+r^2-W.coeff 2*s^2-
         s*(P.coeff 8-T.coeff 9*e)+r*W.coeff 2*e+
         t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5))) :
    v (h*P.coeff 11+2*r)<u ∧ v (2*(c-h*s)-P.coeff 8)<1 := by
  let e := P.coeff 11
  have he : v e≤u := (hP 11).2 (by decide)
  have he' : v e≤1 := he.trans us.le
  have hr' := hr.trans us.le
  have times {x y : K} (hx : v x≤1) (hy : v y≤1) := Six.times_bounded v hx hy
  have mul {x y : K} (hx : v x≤1) (hy : v y≤u) : v (x*y)≤u := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans hy
  dsimp only at a b
  constructor
  · apply tiny_factor up hs
    have eq : s*(h*P.coeff 11+2*r) =
        t*(P.coeff 7-e*V.coeff 4)-O.coeff 11+(c-h*s)*e := by
      dsimp only [e]
      rw [←hk] at a
      linear_combination -a
    have eq4 : v (e*V.coeff 4)≤u := by rw [mul_comm];exact mul (hV 4).1 he
    rw [eq]
    exact v.map_add_le (v.map_sub_le (mul ht (v.map_sub_le ((hP 7).2 (by decide)) eq4))
      ((ho 11).2 (by decide))) (mul hd he)
  have hh : v (2*(c-h*s)-P.coeff 8+T.coeff 9*e)<1 := by
    apply tiny_factor zero_lt_one hs
    have eq : s*(2*(c-h*s)-P.coeff 8+T.coeff 9*e) =
        t^2*L.coeff 6-O.coeff 10-r^2-r*W.coeff 2*e-
        t*(V.coeff 6*P.coeff 8-P.coeff 6+e*(T.coeff 7-W.coeff 1*V.coeff 6-T.coeff 10*V.coeff 5)) := by
      dsimp only [e]
      rw [←hk] at b ⊢
      linear_combination -b
    rw [eq,pow_two,pow_two]
    refine v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_sub_le
      (times (times ht ht) (hL 6).1) (ho 10).1) (times hr' hr'))
      (times (times hr' (hW 2).1) he')) (times ht ?_)
    exact v.map_add_le (v.map_sub_le (times (hV 6).1 (hP 8).1) (hP 6).1)
      (times he' (v.map_sub_le (v.map_sub_le (hT 7).1 (times (hW 1).1 (hV 6).1))
      (times (hT 10).1 (hV 5).1)))
  have q := v.map_sub_lt hh ((mul (hT 9).1 he).trans_lt us)
  rwa [add_sub_cancel_right] at q

end
#print axioms half_known
#print axioms odd_coordinate
#print axioms even_coordinate
#print axioms row_limits
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
