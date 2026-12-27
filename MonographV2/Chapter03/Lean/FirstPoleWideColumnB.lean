import FirstPoleWideColumnA
import FirstPoleWideSlots
import FirstPoleWideGrade

/-! The rescaled quotient column in degrees six, five and three has residues minus three, zero and zero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

variable {A : ValuationSubring K} {τ : K}
theorem vertical_shift {V W L P R S : K[X]} {t s r h : K} {i : ℕ}
    (hn : τ≠0)
    (pole : 1<A.valuation t) (big : A.valuation t < A.valuation s)
    (hw : Centered W 4) (hr : A.valuation r≤A.valuation τ)
    (gv : (parityGrade A.valuation (A.valuation τ)).Good V)
    (gw : (parityGrade A.valuation (A.valuation τ)).Good W)
    (gr : (parityGrade A.valuation (A.valuation τ)).Good R)
    (gs : (parityGrade A.valuation (A.valuation τ)).Good S)
    (a : A.valuation (s*W.coeff 1)≤A.valuation τ) (u : A.valuation τ<1)
    (hi : i=6 ∨ i=5 ∨ i=3)
    (eq : (L.coeff i-(if i=3 then P.coeff 11 else 0))+W.coeff 1*V.coeff (i-1) =
      (t/s)^2*(cut V i R-3*r*W.coeff (i-1))+(t/s)*(cut V i S-4*r*(if i=3 then 1 else 0))-
      (t^2/s)*((t/s)*cut V i (W*W)+3*cut V i (axis h*W))) :
    reads A (s*(L.coeff i-(if i=3 then P.coeff 11 else 0))/τ^(i%2)/t^2)
      (-3*(if i=6 then 1 else 0)) := by
  let g := parityGrade A.valuation (A.valuation τ)
  have k : g.Good (W*W) := g.good_mul gw gw
  have three : g.pure 0 3 := ⟨(Quartic.three (A:=A)).1,fun n => False.elim (by omega)⟩
  have four : g.pure 0 4 := by
    rw [show (4:K)=3+1 by ring]
    exact g.add three g.one
  have r1 : g.pure 1 r := ⟨hr.trans u.le,fun _ => hr⟩
  have rr : g.pure i (3*r*W.coeff (i-1)) := by
    have q := g.mul (g.mul three r1) (gw (i-1))
    rw [show 0+1+(i-1)=i by omega] at q
    exact q
  have rs : g.pure i (4*r*(if i=3 then 1 else 0)) := by
    split
    · rw [mul_one]
      have e := g.mul four r1
      exact ⟨e.1,fun _ => e.2 (by decide)⟩
    rw [mul_zero]
    exact g.zero _
  have mr : g.pure i (cut V i R-3*r*W.coeff (i-1)) := by
    rw [sub_eq_add_neg]
    exact g.add (bounded_cut _ _ _ _ i gv gr) (g.neg rr)
  have ms : g.pure i (cut V i S-4*r*(if i=3 then 1 else 0)) := by
    rw [sub_eq_add_neg]
    exact g.add (bounded_cut _ _ _ _ i gv gs) (g.neg rs)
  have l : g.pure i (s*W.coeff 1) := ⟨a.trans u.le,fun _ => a⟩
  refine vertical_norm pole big (rescale_le hn mr) (rescale_le hn ms)
    (rescale_le hn (bounded_cut _ _ _ _ i gv k)) ?_ (rescale_le hn l) (gv _).1 eq
  obtain ⟨q,b,c,_⟩ := axis_slots (V:=V) hw h
  rcases hi with rfl|rfl|rfl
  · rw [q,ite_eq_left rfl,show (6:ℕ)%2=0 by decide,pow_zero,div_one]
    exact ⟨(map_one _).le,red_one _⟩
  · rw [b,zero_div,ite_eq_right (by decide)]
    exact reads.of_lt (by rw [map_zero];exact zero_lt_one)
  rw [c,ite_eq_right (by decide),show (3:ℕ)%2=1 by decide,pow_one]
  apply reads.tiny (pole.trans big)
  rw [map_div₀]
  exact (div_le_one₀ (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn))).mpr a

#print axioms vertical_shift
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
