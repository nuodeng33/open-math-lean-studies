import FirstPoleWideLogic
import FirstPoleWideBasis
import FirstPoleTraceSlices

/-! Reconstruct the linear, quadratic and cubic coefficients from the high coordinates by monic division. This leaves three independent entries in the constant column. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4700000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

variable {A : ValuationSubring K} [CharZero (ResidueField A)]
variable {ω : K} {D : IntermediateField ℚ (ResidueField A)}
variable {Y T V W L P O Q : K[X]}

theorem zeroth_quotient (hv : Centered V 8) (hp : P.natDegree≤11)
    (hq : P+T*V=Q) (p10 : P.coeff 10=0) (p9 : P.coeff 9=V.coeff 6*P.coeff 11) :
    shiftH0 Q V=T+freeQuot V P := by
  have r := reciprocal_const hv hp hq p10 p9
  have q : shiftR0 Q V+V*shiftH0 Q V=Q := modByMonic_add_div _ _
  rw [r] at q
  apply mul_left_cancel₀ hv.monic.ne_zero
  linear_combination q-hq

theorem track_reciprocal (hn : ω≠0) (hs : A.valuation ω<1) (hv : Centered V 8)
    (hp : P.natDegree≤11) (hq : P+T*V=Q)
    (p10 : P.coeff 10=0) (p9 : P.coeff 9=V.coeff 6*P.coeff 11)
    (t : tracked A ω D T) (v : tracked A ω D V)
    (p8 : known A ω D 8 (P.coeff 8)) (p11 : known A ω D 11 (P.coeff 11)) :
    tracked A ω D (shiftH0 Q V) := by
  rw [zeroth_quotient hv hp hq p10 p9]
  have e : known A ω D 3 (P.coeff 11) := known.cast (by decide) p11
  have c : known A ω D 0 (P.coeff 8-P.coeff 11*V.coeff 5) :=
    known.sub hn (known.cast (by decide) p8)
      (known.cast (by decide) (known.mul hn hs p11 (v.known_at 5)))
  exact t.add hn (e.mono.add hn c.C)

theorem track_inputs {t c s r z : K} (h : Window A ω T V W L P O t c s r z)
    (t0 : T.coeff 0=0) (t4 : T.coeff 4=0)
    (b : BasisEntries (view A ω V) (view A ω W) (view A ω L) (view A ω P) D)
    (v3 : view A ω V 3∈D)
    (y : Vanishing (view A ω L) (view A ω P)) :
    tracked A ω D T ∧ tracked A ω D V ∧ tracked A ω D (wbar V W) := by
  have v : tracked A ω D V := by
    refine tracked_centered (n:=6) h.oct (by decide) h.good.v0 ?_
    intro i hi
    interval_cases i
    · exact b.v0
    · exact b.v1
    · exact b.v2
    · exact v3
    · exact b.v4
    · exact b.v5
    · exact b.v6
  have w : tracked A ω D W := by
    refine tracked_centered (n:=2) h.quart (by decide) h.good.w ?_
    intro i hi
    interval_cases i
    · exact b.w0
    · exact b.w1
    · exact b.w2
  have l : tracked A ω D L := by
    refine tracked_free_lower h.ne h.small h.div t0 t4 h.deg h.good.l v w ?_
    intro i hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact b.l1
    · exact b.l2
    · rw [y.l3];exact D.zero_mem
    · rw [y.l5];exact D.zero_mem
    · rw [y.l6];exact D.zero_mem
  have tt : tracked A ω D T := by rw [h.div];exact l.add h.ne (v.mul h.ne h.small w)
  exact ⟨tt,v,tracked_wbar_slots h.ne h.small (v.known_at 6) (v.known_at 5) w⟩

#print axioms zeroth_quotient
#print axioms track_reciprocal
#print axioms track_inputs
end

section

variable {A : ValuationSubring K} [CharZero (ResidueField A)]
variable {ω : K} {D : IntermediateField ℚ (ResidueField A)}
variable {Y T V W L P O : K[X]} {t c s r z : K}

theorem silent_shifts {q : K} (hn : ω≠0) (hω : A.valuation ω<1)
    (m : 1<A.valuation q) (hs : A.valuation (q*s)≤1) (hr : A.valuation (q*r)≤A.valuation ω) :
    known A ω D 2 s ∧ known A ω D 1 r := by
  have bs := tiny_factor zero_lt_one m hs
  have br := tiny_factor (pos_of_ne_zero (A.valuation.ne_zero_iff.mpr hn)) m hr
  refine ⟨⟨⟨bs.le,fun h => False.elim (by omega)⟩,?_⟩,⟨⟨(br.trans hω).le,fun _ => br.le⟩,?_⟩⟩
  · rw [layer_even _ _ (by decide),(reads.of_lt bs).2]
    exact D.zero_mem
  rw [view_vanish hn br (by decide)]
  exact D.zero_mem

theorem Window.auxiliary_known
    (h : Window A ω T (vOf Y T) (wOf Y T) (lOf Y T) (pOf Y T) (Y%ₘT) t c s r z)
    (ht : Centered T 12) (t0 : T.coeff 0=0) (t4 : T.coeff 4=0)
    (p10 : (pOf Y T).coeff 10=0) (p9 : (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11)
    (sx : known A ω D 2 s) (rx : known A ω D 1 r)
    (b : BasisEntries (view A ω (vOf Y T)) (view A ω (wOf Y T))
      (view A ω (lOf Y T)) (view A ω (pOf Y T)) D)
    (v3 : view A ω (vOf Y T) 3∈D) (y : Vanishing (view A ω (lOf Y T)) (view A ω (pOf Y T)))
    (i : ℕ) (hi : low i) :
    red A (row ω Y T s r i).m∈D ∧ red A (row ω Y T s r i).n∈D ∧
      red A (row ω Y T s r i).e∈D := by
  let P := pOf Y T
  let Q := Y/ₘT
  let V := vOf Y T
  let U := wbar V (wOf Y T)
  obtain ⟨tt,tv,tu⟩ := track_inputs h t0 t4 b v3 y
  have e : known A ω D 11 (P.coeff 11) := by
    refine ⟨h.good.p 11,?_⟩
    change view A ω (pOf Y T) 11∈D
    rw [y.p11]
    exact D.zero_mem
  have u : known A ω D 8 (P.coeff 8) := ⟨h.good.p 8,b.p8⟩
  have q : P+T*V=Q := modByMonic_add_div _ _
  have fq := track_reciprocal h.ne h.small h.oct (Nat.le_of_lt_succ (p_bound ht))
    q p10 p9 tt tv u e
  have k : V.natDegree%4=0 := by rw [show V.natDegree=8 from h.oct.degree]
  obtain ⟨a1,b1⟩ := tracked.division h.ne h.small (tu.mul h.ne h.small fq) tv h.oct.monic k
  obtain ⟨a2,b2⟩ := tracked.division h.ne h.small (tu.mul h.ne h.small a1) tv h.oct.monic k
  have b3 := (tracked.division h.ne h.small (tu.mul h.ne h.small a2) tv h.oct.monic k).2
  have sh : known A ω D i (shiftLin s r U i) :=
    graded_shift (traceGrade A h.ne h.small D) sx rx ((trace_iff h.ne h.small U).mpr tu) i hi
  have m := known.sub h.ne (b1.known_at i) sh
  exact ⟨m.2,b2.2 i,b3.2 i⟩

#print axioms silent_shifts
#print axioms Window.auxiliary_known
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
