import FirstPoleHighLabels

/-! The unit-ratio case leaves only two extra scalars after the quotient pivots. Check the full count against the original target. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section
variable {E : Type} [Field E] [CharZero E]

structure BasisEntries (v w l p : ℕ → E) (D : IntermediateField ℚ E) : Prop where
  v0 : v 0∈D
  v1 : v 1∈D
  v2 : v 2∈D
  v4 : v 4∈D
  v5 : v 5∈D
  v6 : v 6∈D
  w0 : w 0∈D
  w1 : w 1∈D
  w2 : w 2∈D
  l1 : l 1∈D
  l2 : l 2∈D
  p0 : p 0∈D
  p1 : p 1∈D
  p2 : p 2∈D
  p4 : p 4∈D
  p8 : p 8∈D

structure LastEntries (v l p : ℕ → E) (D : IntermediateField ℚ E) : Prop where
  v3 : v 3∈D
  l3 : l 3∈D
  l5 : l 5∈D
  l6 : l 6∈D
  p3 : p 3∈D
  p5 : p 5∈D
  p6 : p 6∈D
  p7 : p 7∈D
  p11 : p 11∈D

def two_extra (v w l p : ℕ → E) :=
  ∃ a b : E, ∀ D : IntermediateField ℚ E, BasisEntries v w l p D →
    a∈D → b∈D → LastEntries v l p D

variable [CharZero K] [Algebra PencilField K] {A : ValuationSubring K}

theorem no_two_extra [CharZero (ResidueField A)] (hc : CenteredAtZero A.valuation)
    (x : AffineB.Fiber (target K dst₁)) (ht : Six.bounded A.valuation (highCoeffs x.val))
    (eq : oddScale A.valuation x=A.valuation (parameter K)) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let V := vOf Y T
    let W := wOf Y T
    let L := lOf Y T
    let P := pOf Y T
    let f := view A (parameter K)
    ¬two_extra (f V) (f W) (f L) (f P) := by
  intro w Y T V W L P f
  rintro ⟨a,b,rule⟩
  let τ := parameter K
  let O := Y%ₘT
  let z : Fin 30 → ResidueField A :=
    ![f V 0,f V 1,f V 2,f V 4,f V 5,f V 6,f W 0,f W 1,f W 2,f L 1,f L 2,
      f P 0,f P 1,f P 2,f P 4,f P 8,a,b,
      f O 0,f O 1,f O 2,f O 3,f O 4,f O 5,f O 6,f O 7,f O 8,f O 9,f O 10,f O 11]
  let D := IntermediateField.adjoin ℚ (Set.range z)
  have all (i : Fin 30) : z i∈D := IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  have known : BasisEntries (f V) (f W) (f L) (f P) D := by
    exact ⟨all 0,all 1,all 2,all 3,all 4,all 5,all 6,all 7,all 8,all 9,all 10,
      all 11,all 12,all 13,all 14,all 15⟩
  have h := rule D known (all 16) (all 17)
  have hn : τ≠0 := parameter_ne K
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hl : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree≤7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have sc := scaled_divisions hc x ht
  rw [eq] at sc
  obtain ⟨_,_,v0,p0,w0,l0,r0⟩ := sc
  have tv : tracked A τ D V := by
    refine tracked_centered (n:=6) (v_top hy ok.cent) (by decide) v0 ?_
    intro j hj
    interval_cases j
    · exact known.v0
    · exact known.v1
    · exact known.v2
    · exact h.v3
    · exact known.v4
    · exact known.v5
    · exact known.v6
  have tw : tracked A τ D W := by
    refine tracked_centered (n:=2) (w_top hy ok.cent) (by decide) w0 ?_
    intro j hj
    interval_cases j
    · exact known.w0
    · exact known.w1
    · exact known.w2
  have tl : tracked A τ D L := by
    refine tracked_free_lower hn hc.small hT ok.z0 ok.z4 hl l0 tv tw ?_
    intro j hj
    change f L j∈D
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact known.l1
    · exact known.l2
    · exact h.l3
    · exact h.l5
    exact h.l6
  have tp : tracked A τ D P := by
    have h9 : P.coeff 9=V.coeff 6*P.coeff 11 := by
      change (pOf Y T).coeff 9=(vOf Y T).coeff 6*(pOf Y T).coeff 11
      rw [ok.P9,ok.P11,mul_assoc]
    refine tracked_p hn hc.small (Nat.le_of_lt_succ (p_bound ok.cent)) p0 tv ok.P10 h9 ?_
    intro j hj
    change f P j∈D
    rcases hj with hg|rfl
    · interval_cases j
      · exact known.p0
      · exact known.p1
      · exact known.p2
      · exact h.p3
      · exact known.p4
      · exact h.p5
      · exact h.p6
      · exact h.p7
      · exact known.p8
    exact h.p11
  have tr : tracked A τ D O := by
    have bo : O.natDegree≤11 := Nat.le_of_lt_succ (rem_bound ok.cent.monic ok.cent.degree (by decide))
    refine tracked_degree bo r0 ?_
    intro j hj
    interval_cases j
    · exact all 18
    · exact all 19
    · exact all 20
    · exact all 21
    · exact all 22
    · exact all 23
    · exact all 24
    · exact all 25
    · exact all 26
    · exact all 27
    · exact all 28
    · exact all 29
  apply too_few hc x z (by decide)
  exact tracked.eval_rows hn hc.small hT (v_decompose Y T) tv tw tl tp tr

#print axioms no_two_extra
end

section
variable {E : Type} [Field E]

def firstK (v w : ℕ → E) := v 6-2*w 2
def directionL (v w : ℕ → E) := v 5-2*w 1
def directionH (v w : ℕ → E) := v 3-v 6*w 1-v 5*w 2+2*w 2*w 1
def directionJ (w l : ℕ → E) := l 3-w 2*l 5-w 1*l 6
def directionN (v p : ℕ → E) := v 4*p 11-p 7
def entry (v p : ℕ → E) (i : ℕ) := p i-p 8*v i
def joint_entry (v w p : ℕ → E) := entry v p 3-w 2*entry v p 5-w 1*entry v p 6

variable [CharZero E] {v w l p : ℕ → E}

theorem BasisEntries.factors {D : IntermediateField ℚ E} (h : BasisEntries v w l p D) :
    (2:E)∈D ∧ firstK v w∈D ∧ directionL v w∈D := by
  have two : (2:E)∈D := by
    rw [show (2:E)=1+1 by ring]
    exact D.add_mem D.one_mem D.one_mem
  exact ⟨two,D.sub_mem h.v6 (D.mul_mem two h.w2),D.sub_mem h.v5 (D.mul_mem two h.w1)⟩

theorem BasisEntries.recover_v {D : IntermediateField ℚ E} (h : BasisEntries v w l p D)
    (a : directionH v w∈D) : v 3∈D := by
  rw [show v 3=directionH v w -2*w 2*w 1+v 5*w 2+v 6*w 1 by unfold directionH;ring]
  exact D.add_mem (D.add_mem (D.sub_mem a (D.mul_mem (D.mul_mem h.factors.1 h.w2) h.w1))
    (D.mul_mem h.v5 h.w2)) (D.mul_mem h.v6 h.w1)

theorem BasisEntries.recover_p {D : IntermediateField ℚ E} (h : BasisEntries v w l p D)
    (ch : v 3∈D) (f : l 6∈D) (g : l 5∈D) (j : l 3∈D)
    (a : p 11∈D) (b : p 7∈D) (r : entry v p 6∈D) (s : entry v p 5∈D)
    (u : entry v p 3∈D) : LastEntries v l p D := by
  have get (i : ℕ) (x : v i∈D) (y : entry v p i∈D) : p i∈D := by
    rw [show p i=entry v p i+p 8*v i by unfold entry;ring]
    exact D.add_mem y (D.mul_mem h.p8 x)
  exact ⟨ch,j,g,f,get 3 ch u,get 5 h.v5 s,get 6 h.v6 r,b,a⟩

theorem unit_count {q β : E} (h : q≠0)
    (ep : p 11=0) (en : p 7=0)
    (k : firstK v w=2*q*l 6) (m : directionL v w=2*q*l 5)
    (h0 : directionH v w=2*firstK v w*directionL v w)
    (jj : directionH v w=2*q*directionJ w l)
    (a : entry v p 6+β*l 6=0) (b : entry v p 5+β*l 5=0)
    (c : entry v p 3+β*l 3=0) :
    two_extra v w l p := by
  refine ⟨q,β,?_⟩
  intro D basis hq hb
  obtain ⟨two,x,y⟩ := basis.factors
  have ha : directionH v w∈D := by rw [h0];exact D.mul_mem (D.mul_mem two x) y
  have get {r s : E} (m : r∈D) (e : r=2*q*s) : s∈D := by
    have t := D.div_mem m (D.mul_mem two hq)
    rwa [e,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero h)] at t
  have f := get x k
  have g := get y m
  have j : l 3∈D := by
    rw [show l 3=directionJ w l+w 1*l 6+w 2*l 5 by unfold directionJ;ring]
    exact D.add_mem (D.add_mem (get ha jj) (D.mul_mem basis.w1 f)) (D.mul_mem basis.w2 g)
  have solve {r s : E} (m : s∈D) (e : r+β*s=0) : r∈D := by
    rw [eq_neg_of_add_eq_zero_left e]
    exact D.neg_mem (D.mul_mem hb m)
  exact basis.recover_p (basis.recover_v ha) f g j
    (by rw [ep];exact D.zero_mem) (by rw [en];exact D.zero_mem)
    (solve f a) (solve g b) (solve j c)

#print axioms unit_count
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
