import SecondPoleLinkElimination
import Mathlib.Algebra.Polynomial.Coeff

/-! A common root of two cubics gives a polynomial constraint even when a
subresultant vanishes. No quotient or separability assumption is used. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Set Polynomial MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000

variable {E : Type} [Field E]

def cubic (a b c d x : E) := a+b*x+c*x^2+d*x^3

def obstruction (a b c d e f g h : E) : E :=
  let l := h*a-d*e
  let m := h*b-d*f
  let n := h*c-d*g
  let A := n*a
  let B := n*b-d*l
  let C₀ := n*c-d*m
  let N := C₀*l-n*A
  let D := n*B-C₀*m
  a*D^3+b*N*D^2+c*N^2*D+d*N^3

theorem obstruction_zero (a b c d e f g h x : E) (hp : cubic a b c d x=0)
    (hq : cubic e f g h x=0) : obstruction a b c d e f g h=0 := by
  let l := h*a-d*e
  let m := h*b-d*f
  let n := h*c-d*g
  let A := n*a
  let B := n*b-d*l
  let C₀ := n*c-d*m
  let N := C₀*l-n*A
  let D := n*B-C₀*m
  unfold cubic at hp hq
  have hr : l+m*x+n*x^2=0 := by
    unfold l m n
    linear_combination h*hp-d*hq
  have hs : A+B*x+C₀*x^2=0 := by
    unfold A B C₀
    linear_combination n*hp-d*x*hr
  have ht : N = D*x := by
    unfold N D
    linear_combination C₀*hr-n*hs
  change a*D^3+b*N*D^2+c*N^2*D+d*N^3=0
  rw [ht]
  linear_combination D^3*hp

theorem Closed.sub {R : E → E → Prop} (g : Closed R) {a b c d : E}
    (h₁ : R a b) (h₂ : R c d) : R (a-c) (b-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact g.add h₁ (g.neg h₂)

theorem Closed.pow {R : E → E → Prop} (g : Closed R) {a b : E}
    (h : R a b) (n : ℕ) : R (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];simpa only [Nat.cast_one] using g.nat 1
  | succ n ih => rw [pow_succ,pow_succ];exact g.mul ih h

theorem obstruction_rel {R : E → E → Prop} (r : Closed R)
    {a b c d e f g h a' b' c' d' e' f' g' h' : E}
    (ra : R a a') (rb : R b b') (rc : R c c') (rd : R d d')
    (re : R e e') (rf : R f f') (rg : R g g') (rh : R h h') :
    R (obstruction a b c d e f g h) (obstruction a' b' c' d' e' f' g' h') := by
  unfold obstruction
  dsimp only
  repeat' first | assumption | apply r.add | apply r.mul | apply r.sub | apply r.pow

variable [Algebra ℚ E]

def tracked (p : Fin 8 → E) (x y : E) : Prop :=
  x ∈ IntermediateField.adjoin ℚ (range p) ∧ sample p x y

theorem tracked_input (p : Fin 8 → E) (i : Fin 8) : tracked p (p i) 1 :=
  ⟨input_mem p i,sample_input p i⟩

theorem closed_tracked (p : Fin 8 → E) : Closed (tracked p) where
  nat := fun n => ⟨(IntermediateField.adjoin ℚ (range p)).natCast_mem n,(closed_sample p).nat n⟩
  mul := fun x y => ⟨(IntermediateField.adjoin ℚ (range p)).mul_mem x.1 y.1,
    (closed_sample p).mul x.2 y.2⟩
  add := fun x y => ⟨(IntermediateField.adjoin ℚ (range p)).add_mem x.1 y.1,
    (closed_sample p).add x.2 y.2⟩
  neg := fun x => ⟨(IntermediateField.adjoin ℚ (range p)).neg_mem x.1,(closed_sample p).neg x.2⟩
  inv := fun x hx hy => ⟨(IntermediateField.adjoin ℚ (range p)).inv_mem x.1,
    (closed_sample p).inv x.2 hx hy⟩

/-- The cubic is monic up to its nonzero leading coefficient. Its root is in
the algebraic closure of the retained coordinates. -/
theorem cubic_closure (p : Fin 8 → E) (a b c d x : E)
    (ha : a ∈ IntermediateField.adjoin ℚ (range p))
    (hb : b ∈ IntermediateField.adjoin ℚ (range p))
    (hc : c ∈ IntermediateField.adjoin ℚ (range p))
    (hd : d ∈ IntermediateField.adjoin ℚ (range p)) (hd' : d ≠ 0)
    (hp : cubic a b c d x=0) :
    x ∈ (AlgebraicIndependent.matroid ℚ E).closure (range p) := by
  let M := AlgebraicIndependent.matroid ℚ E
  let K := IntermediateField.adjoin ℚ (range p)
  have hK : (K:Set E) ⊆ M.closure (range p) := fun _ hy => adjoin_in_closure hy
  apply Matroid.closure_subset_closure_of_subset_closure hK
  rw [AlgebraicIndependent.matroid_closure_eq]
  apply (Subalgebra.mem_algebraicClosure _ _).mpr
  let A := Algebra.adjoin ℚ (K:Set E)
  let liftK := fun (y : E) (hy : y∈K) => (⟨y,Algebra.subset_adjoin hy⟩:A)
  let P : A[X] := C (liftK a ha)+C (liftK b hb)*X+C (liftK c hc)*X^2+C (liftK d hd)*X^3
  have hP : P.coeff 3 = liftK d hd := by
    simp [P,coeff_C_mul,coeff_X_pow]
  have hne : P ≠ 0 := by
    intro h
    rw [h,coeff_zero] at hP
    exact hd' (congrArg Subtype.val hP.symm)
  refine ⟨P,hne,?_⟩
  simp only [P,map_add,map_mul,map_pow,aeval_C,aeval_X]
  exact hp

/-- Any common root in an eight-label field forces rank < 8 after adjoining
the root, provided the concrete specialized obstruction is nonzero. -/
theorem cubic_rank_drop (p : Fin 8 → E) (x : E)
    {a b c d e f g h a' b' c' d' e' f' g' h' : E}
    (ra : tracked p a a') (rb : tracked p b b') (rc : tracked p c c') (rd : tracked p d d')
    (re : tracked p e e') (rf : tracked p f f') (rg : tracked p g g') (rh : tracked p h h')
    (hd : d ≠ 0) (hp : cubic a b c d x = 0) (hq : cubic e f g h x = 0)
    (hn : obstruction a' b' c' d' e' f' g' h' ≠ 0) :
    trRank (insert x (range p)) < 8 := by
  let M := AlgebraicIndependent.matroid ℚ E
  have hk := cubic_closure p a b c d x ra.1 rb.1 rc.1 rd.1 hd hp
  have hsub : insert x (range p) ⊆ M.closure (range p) := by
    exact insert_subset hk (fun _ hy => adjoin_in_closure (IntermediateField.subset_adjoin _ _ hy))
  have hl := M.eRk_mono hsub
  rw [M.eRk_closure_eq] at hl
  apply hl.trans_lt
  apply rank_range_dep p
  intro hi
  have hs := obstruction_rel (closed_sample p) ra.2 rb.2 rc.2 rd.2 re.2 rf.2 rg.2 rh.2
  exact hn (sample_zero p hi hs (obstruction_zero _ _ _ _ _ _ _ _ x hp hq))

#print axioms cubic
#print axioms obstruction
#print axioms obstruction_zero
#print axioms Closed.sub
#print axioms Closed.pow
#print axioms obstruction_rel
#print axioms tracked
#print axioms tracked_input
#print axioms closed_tracked
#print axioms cubic_closure
#print axioms cubic_rank_drop
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

/-! The two open-plane systems reduce to pairs of cubic polynomials in k.
The constraints are read from three mixed rows after the constant pivot. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Set MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
variable {E : Type} [Field E]

/-- Two projected rows. This elimination uses whichever component survives. -/
theorem common_minor (k a b c d e f g x y : E) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h₁ : (a+6*k)*x+(b+c*k)*y=0)
    (h₂ : (d+e*k)*x+(f+g*k+(-36)*k^2)*y=0) :
    cubic (a*f-b*d) (a*g+6*f-b*e-c*d) (6*g-36*a-c*e) (-216) k=0 := by
  unfold cubic
  rcases hxy with hx|hy
  · apply mul_left_cancel₀ hx
    linear_combination (f+g*k+(-36)*k^2)*h₁-(b+c*k)*h₂
  apply mul_left_cancel₀ hy
  linear_combination (a+6*k)*h₂-(d+e*k)*h₁

theorem other_minor (k a b c d e f g h x y : E) (hxy : x ≠ 0 ∨ y ≠ 0)
    (h₁ : (a+6*k)*x+(b+c*k)*y=0)
    (h₂ : (d+e*k)*x+(f+g*k+h*k^2)*y=0) :
    cubic (a*f-b*d) (a*g+6*f-b*e-c*d) (6*g+h*a-c*e) (6*h) k=0 := by
  unfold cubic
  rcases hxy with hx|hy
  · apply mul_left_cancel₀ hx
    linear_combination (f+g*k+h*k^2)*h₁-(b+c*k)*h₂
  apply mul_left_cancel₀ hy
  linear_combination (a+6*k)*h₂-(d+e*k)*h₁

variable [Algebra ℚ E] [CharZero E]

theorem minor_rank (p : Fin 8 → E) (k x y : E)
    {a b c d e f g D F G H J a' b' c' d' e' f' g' D' F' G' H' J' : E}
    (ra : tracked p a a') (rb : tracked p b b') (rc : tracked p c c')
    (rd : tracked p d d') (re : tracked p e e') (rf : tracked p f f') (rg : tracked p g g')
    (rD : tracked p D D') (rF : tracked p F F') (rG : tracked p G G')
    (rH : tracked p H H') (rJ : tracked p J J')
    (hxy : x ≠ 0 ∨ y ≠ 0)
    (h₁ : (a+6*k)*x+(b+c*k)*y=0)
    (h₂ : (d+e*k)*x+(f+g*k+(-36)*k^2)*y=0)
    (h₃ : (D+F*k)*x+(G+H*k+J*k^2)*y=0)
    (hn : obstruction (a'*f'-b'*d') (a'*g'+6*f'-b'*e'-c'*d') (6*g'-36*a'-c'*e') (-216)
      (a'*G'-b'*D') (a'*H'+6*G'-b'*F'-c'*D') (6*H'+J'*a'-c'*F') (6*J') ≠ 0) :
    trRank (insert k (range p)) < 8 := by
  let r := closed_tracked p
  have hP := common_minor k a b c d e f g x y hxy h₁ h₂
  have hQ := other_minor k a b c D F G H J x y hxy h₁ h₃
  refine cubic_rank_drop p k ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) hP hQ hn
  all_goals
    repeat' first | assumption | apply r.mul | apply r.add | apply r.sub | apply r.neg | exact r.nat 6 | exact r.nat 36 | exact r.nat 216

#print axioms common_minor
#print axioms other_minor
#print axioms minor_rank

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Set MultiplicationBudget.BReflection.QuarterRank
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 48000
variable {E : Type} [Field E]
def openA0 (a c p F k : E) : E :=
  ((a*((p*((12:ℕ):E))+((c*(-((15:ℕ):E)))+((a*((3:ℕ):E))+(F*(-((6:ℕ):E)))))))+((p*((p*((6:ℕ):E))+(c*(-((18:ℕ):E)))))+((k*((6:ℕ):E))+(c*(c*((12:ℕ):E))))))

#print axioms openA0

def openB0 (a c p r F k G : E) : E :=
  ((a*((p*((p*(-((240:ℕ):E)))+((c*((486:ℕ):E))+((a*(-((114:ℕ):E)))+(F*((36:ℕ):E))))))+((c*((c*(-((228:ℕ):E)))+((a*((114:ℕ):E))+(F*(-((6:ℕ):E))))))+((a*((a*(-((18:ℕ):E)))+(F*((42:ℕ):E))))+((r*((72:ℕ):E))+((k*(-((180:ℕ):E)))+(G*(-((24:ℕ):E)))))))))+((p*((p*((p*(-((72:ℕ):E)))+(c*((252:ℕ):E))))+((k*(-((72:ℕ):E)))+(c*(c*(-((252:ℕ):E)))))))+(c*((k*((36:ℕ):E))+(c*(c*((72:ℕ):E)))))))

#print axioms openB0

def openA1 (a c p r F k G : E) : E :=
  ((p*((p*((p*((8:ℕ):E))+((c*(-((20:ℕ):E)))+((a*((6:ℕ):E))+(F*(-((2:ℕ):E)))))))+((c*((c*((10:ℕ):E))+((a*(-((6:ℕ):E)))+(F*((2:ℕ):E)))))+((a*((a*((6:ℕ):E))+(F*((6:ℕ):E))))+((r*(-((6:ℕ):E)))+((k*((12:ℕ):E))+(G*((2:ℕ):E))))))))+((c*((a*((c*(-((3:ℕ):E)))+((a*(-((3:ℕ):E)))+(F*(-((15:ℕ):E))))))+((r*((6:ℕ):E))+((k*(-((6:ℕ):E)))+((c*(c*((2:ℕ):E)))+((G*(-((2:ℕ):E)))+(F*(F*(-((2:ℕ):E))))))))))+((F*((a*((a*(-((3:ℕ):E)))+(F*(-((4:ℕ):E)))))+((r*((6:ℕ):E))+((k*(-((6:ℕ):E)))+(G*(-((2:ℕ):E)))))))+(a*((r*((3:ℕ):E))+(G*(-((1:ℕ):E))))))))

#print axioms openA1

def openB1 (a c p r F k t G : E) : E :=
  ((c*((p*((p*((p*((336:ℕ):E))+((c*(-((384:ℕ):E)))+((a*((612:ℕ):E))+(F*(-((144:ℕ):E)))))))+((c*((c*((180:ℕ):E))+((a*(-((384:ℕ):E)))+(F*((192:ℕ):E)))))+((a*((a*(-((102:ℕ):E)))+(F*(-((54:ℕ):E)))))+((r*((24:ℕ):E))+((k*((132:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*((36:ℕ):E))))))))))+((c*((c*((c*(-((36:ℕ):E)))+((a*((38:ℕ):E))+(F*(-((72:ℕ):E))))))+((a*((a*((234:ℕ):E))+(F*((54:ℕ):E))))+((r*(-((48:ℕ):E)))+((k*(-((12:ℕ):E)))+((G*((48:ℕ):E))+(F*(F*(-((12:ℕ):E))))))))))+((a*((a*((a*(-((180:ℕ):E)))+(F*((234:ℕ):E))))+((r*(-((48:ℕ):E)))+((k*((258:ℕ):E))+((G*(-((42:ℕ):E)))+(F*(F*((54:ℕ):E))))))))+((F*((r*(-((48:ℕ):E)))+(k*(-((24:ℕ):E)))))+(t*(-((48:ℕ):E))))))))+((p*((p*((p*((p*(-((96:ℕ):E)))+((a*(-((248:ℕ):E)))+(F*((24:ℕ):E)))))+((a*((a*(-((132:ℕ):E)))+(F*((48:ℕ):E))))+((r*((24:ℕ):E))+((k*(-((156:ℕ):E)))+((G*(-((24:ℕ):E)))+(F*(F*(-((12:ℕ):E))))))))))+((a*((a*((a*((162:ℕ):E))+(F*(-((210:ℕ):E)))))+((r*((48:ℕ):E))+((k*(-((384:ℕ):E)))+(G*((12:ℕ):E))))))+((F*((r*((48:ℕ):E))+(k*((24:ℕ):E))))+(t*((48:ℕ):E))))))+((a*((a*((F*((a*(-((180:ℕ):E)))+(F*((90:ℕ):E))))+((r*((360:ℕ):E))+((k*(-((450:ℕ):E)))+(G*(-((90:ℕ):E)))))))+((F*((r*(-((96:ℕ):E)))+((k*((96:ℕ):E))+(F*(F*(-((4:ℕ):E)))))))+(t*((192:ℕ):E)))))+((k*((r*((72:ℕ):E))+((k*(-((36:ℕ):E)))+((G*(-((72:ℕ):E)))+(F*(F*(-((12:ℕ):E))))))))+((r*((r*(-((36:ℕ):E)))+(G*((72:ℕ):E))))+((t*(F*(-((48:ℕ):E))))+(G*(G*(-((12:ℕ):E))))))))))

#print axioms openB1

def openA2 (a c p r F k t G : E) : E :=
  ((a*((c*((p*((p*(-((3:ℕ):E)))+((c*(-((9:ℕ):E)))+((a*((17:ℕ):E))+(F*((6:ℕ):E))))))+((c*((c*((6:ℕ):E))+((a*(-((4:ℕ):E)))+(F*(-((3:ℕ):E))))))+((a*((a*(-((6:ℕ):E)))+(F*(-((29:ℕ):E)))))+((r*((9:ℕ):E))+((k*(-((12:ℕ):E)))+((G*(-((8:ℕ):E)))+(F*(F*(-((11:ℕ):E)))))))))))+((p*((p*((p*((6:ℕ):E))+((a*(-((13:ℕ):E)))+(F*(-((6:ℕ):E))))))+((a*((a*((6:ℕ):E))+(F*((26:ℕ):E))))+((r*(-((15:ℕ):E)))+((k*((18:ℕ):E))+(G*((7:ℕ):E)))))))+((a*((F*((a*(-((6:ℕ):E)))+(F*(-((15:ℕ):E)))))+((r*((15:ℕ):E))+((k*(-((12:ℕ):E)))+(G*(-((2:ℕ):E)))))))+((F*((r*((25:ℕ):E))+((k*(-((30:ℕ):E)))+(G*(-((7:ℕ):E))))))+(t*((8:ℕ):E)))))))+((c*((c*((p*((p*((16:ℕ):E))+((c*(-((14:ℕ):E)))+(F*(-((20:ℕ):E))))))+((c*((c*((4:ℕ):E))+(F*((14:ℕ):E))))+((r*((14:ℕ):E))+((G*((4:ℕ):E))+(F*(F*(-((2:ℕ):E)))))))))+((p*((p*((p*(-((6:ℕ):E)))+(F*((6:ℕ):E))))+((r*(-((28:ℕ):E)))+(G*(-((4:ℕ):E))))))+((F*((r*((20:ℕ):E))+((k*(-((12:ℕ):E)))+(G*(-((2:ℕ):E))))))+(t*((8:ℕ):E))))))+((r*((p*((p*((14:ℕ):E))+(F*(-((8:ℕ):E)))))+((r*(-((6:ℕ):E)))+((k*((12:ℕ):E))+(G*((6:ℕ):E))))))+((t*((p*(-((8:ℕ):E)))+(F*((8:ℕ):E))))+(k*(G*(-((6:ℕ):E))))))))

#print axioms openA2

def openB2 (a c p r F k t G : E) : E :=
  ((a*((p*((p*((p*((p*(-((120:ℕ):E)))+((c*((388:ℕ):E))+((a*(-((16:ℕ):E)))+(F*((168:ℕ):E))))))+((c*((c*(-((498:ℕ):E)))+((a*(-((264:ℕ):E)))+(F*(-((600:ℕ):E))))))+((a*((a*((354:ℕ):E))+(F*(-((156:ℕ):E)))))+((r*(-((72:ℕ):E)))+((k*(-((384:ℕ):E)))+((G*(-((84:ℕ):E)))+(F*(F*(-((60:ℕ):E)))))))))))+((c*((c*((c*((294:ℕ):E))+((a*((414:ℕ):E))+(F*((828:ℕ):E)))))+((a*((a*(-((438:ℕ):E)))+(F*((204:ℕ):E))))+((r*((390:ℕ):E))+((k*((408:ℕ):E))+((G*((78:ℕ):E))+(F*(F*((156:ℕ):E)))))))))+((a*((a*((a*(-((90:ℕ):E)))+(F*(-((672:ℕ):E)))))+((r*((438:ℕ):E))+((k*(-((552:ℕ):E)))+((G*(-((62:ℕ):E)))+(F*(F*((208:ℕ):E))))))))+((F*((r*(-((60:ℕ):E)))+((k*((360:ℕ):E))+(G*((60:ℕ):E)))))+(t*((168:ℕ):E)))))))+((a*((c*((c*((c*(-((134:ℕ):E)))+((a*((84:ℕ):E))+(F*(-((66:ℕ):E))))))+((a*((a*((90:ℕ):E))+(F*((582:ℕ):E))))+((r*(-((168:ℕ):E)))+((k*((192:ℕ):E))+((G*((2:ℕ):E))+(F*(F*((80:ℕ):E)))))))))+((F*((a*((a*((90:ℕ):E))+(F*((348:ℕ):E))))+((r*(-((528:ℕ):E)))+((k*((660:ℕ):E))+((G*((50:ℕ):E))+(F*(F*(-((48:ℕ):E)))))))))+((a*((r*(-((198:ℕ):E)))+((k*((180:ℕ):E))+(G*((30:ℕ):E)))))+(t*(-((90:ℕ):E)))))))+((c*((F*((r*(-((240:ℕ):E)))+((k*(-((36:ℕ):E)))+((c*(c*(-((378:ℕ):E))))+((G*(-((42:ℕ):E)))+(F*(F*(-((16:ℕ):E)))))))))+((c*((r*(-((282:ℕ):E)))+((k*(-((60:ℕ):E)))+(c*(c*(-((64:ℕ):E)))))))+(t*(-((78:ℕ):E))))))+((k*((r*(-((36:ℕ):E)))+((k*(-((72:ℕ):E)))+((G*(-((84:ℕ):E)))+(F*(F*(-((132:ℕ):E))))))))+((G*((r*((72:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*(-((12:ℕ):E)))))))+(F*((t*(-((156:ℕ):E)))+(r*(F*((84:ℕ):E)))))))))))+((c*((p*((p*((p*((p*((120:ℕ):E))+((c*(-((372:ℕ):E)))+(F*(-((168:ℕ):E))))))+((c*((c*((408:ℕ):E))+(F*((492:ℕ):E))))+((r*((516:ℕ):E))+((k*((24:ℕ):E))+((G*((24:ℕ):E))+(F*(F*((12:ℕ):E)))))))))+((c*((c*((c*(-((180:ℕ):E)))+(F*(-((432:ℕ):E)))))+((r*(-((384:ℕ):E)))+((k*(-((48:ℕ):E)))+((G*(-((48:ℕ):E)))+(F*(F*(-((12:ℕ):E)))))))))+((F*((r*(-((396:ℕ):E)))+(k*((168:ℕ):E))))+(t*(-((156:ℕ):E)))))))+((c*((c*((c*((c*((24:ℕ):E))+(F*((108:ℕ):E))))+((r*((84:ℕ):E))+((k*((24:ℕ):E))+((G*((24:ℕ):E))+(F*(F*((12:ℕ):E))))))))+((F*((r*((132:ℕ):E))+(k*(-((24:ℕ):E)))))+(t*((12:ℕ):E)))))+((r*((r*(-((36:ℕ):E)))+((k*((72:ℕ):E))+((G*((48:ℕ):E))+(F*(F*((24:ℕ):E)))))))+((F*((t*((60:ℕ):E))+(k*(F*(-((12:ℕ):E))))))+(G*(G*(-((12:ℕ):E)))))))))+((p*((r*((p*((p*(-((216:ℕ):E)))+(F*((192:ℕ):E))))+((r*((72:ℕ):E))+((k*(-((144:ℕ):E)))+((G*(-((48:ℕ):E)))+(F*(F*(-((24:ℕ):E)))))))))+((t*((p*((144:ℕ):E))+(F*(-((120:ℕ):E)))))+(p*(k*(F*(-((72:ℕ):E))))))))+((t*((r*(-((72:ℕ):E)))+((k*((72:ℕ):E))+((G*((48:ℕ):E))+(F*(F*((24:ℕ):E)))))))+(k*(F*((r*((72:ℕ):E))+(k*(-((72:ℕ):E))))))))))

#print axioms openB2

def planeT (a c p r F k G : E) : E :=
  ((a*((c*((p*(-((1:ℕ):E)))+((c*(-((1:ℕ):E)))+((a*((3:ℕ):E))+F))))+((p*((p*((2:ℕ):E))+(a*(-((3:ℕ):E)))))+((r*(-((5:ℕ):E)))+((k*((6:ℕ):E))+((a*(F*((3:ℕ):E)))+G))))))+((c*((p*((p*(-((2:ℕ):E)))+(c*((4:ℕ):E))))+((r*(-((2:ℕ):E)))+(c*(c*(-((2:ℕ):E)))))))+(r*(p*((2:ℕ):E)))))

#print axioms planeT

theorem planeT_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F k G a₀ c₀ p₀ r₀ F₀ k₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hk : R k k₀) (hG : R G G₀) :
    R (planeT a c p r F k G) (planeT a₀ c₀ p₀ r₀ F₀ k₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hp (g.neg (g.nat 1))) (g.add (g.mul hc (g.neg (g.nat 1))) (g.add (g.mul ha (g.nat 3)) hF)))) (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.mul ha (g.neg (g.nat 3))))) (g.add (g.mul hr (g.neg (g.nat 5))) (g.add (g.mul hk (g.nat 6)) (g.add (g.mul ha (g.mul hF (g.nat 3))) hG)))))) (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 2))) (g.mul hc (g.nat 4)))) (g.add (g.mul hr (g.neg (g.nat 2))) (g.mul hc (g.mul hc (g.neg (g.nat 2))))))) (g.mul hr (g.mul hp (g.nat 2)))))

theorem planeT_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F k G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hk : k ∈ K) (hG : G ∈ K) : planeT a c p r F k G ∈ K :=
  planeT_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (k₀ := k) (G₀ := G) ha hc hp hr hF hk hG

#print axioms planeT_rel
#print axioms planeT_mem

def transverse (a c p r F k t G : E) : Prop :=
  ∃ x y : E, (x ≠ 0 ∨ y ≠ 0) ∧
    openA0 a c p F k*x+openB0 a c p r F k G*y=0 ∧
    openA1 a c p r F k G*x+openB1 a c p r F k t G*y=0 ∧
    openA2 a c p r F k t G*x+openB2 a c p r F k t G*y=0

#print axioms transverse

def lostA00 (a c p F : E) : E :=
  ((a*((p*((12:ℕ):E))+((c*(-((15:ℕ):E)))+((a*((3:ℕ):E))+(F*(-((6:ℕ):E)))))))+((p*((p*((6:ℕ):E))+(c*(-((18:ℕ):E)))))+(c*(c*((12:ℕ):E)))))

#print axioms lostA00

theorem lostA00_rel {R : E → E → Prop} (g : Closed R)
    {a c p F a₀ c₀ p₀ F₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hF : R F F₀) :
    R (lostA00 a c p F) (lostA00 a₀ c₀ p₀ F₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.nat 12)) (g.add (g.mul hc (g.neg (g.nat 15))) (g.add (g.mul ha (g.nat 3)) (g.mul hF (g.neg (g.nat 6))))))) (g.add (g.mul hp (g.add (g.mul hp (g.nat 6)) (g.mul hc (g.neg (g.nat 18))))) (g.mul hc (g.mul hc (g.nat 12)))))

theorem lostA00_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p F : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hF : F ∈ K) : lostA00 a c p F ∈ K :=
  lostA00_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (F₀ := F) ha hc hp hF

#print axioms lostA00_rel
#print axioms lostA00_mem

def lostB00 (a c p r F : E) : E :=
  ((a*((p*((p*(-((240:ℕ):E)))+((c*((486:ℕ):E))+((a*(-((114:ℕ):E)))+(F*((36:ℕ):E))))))+((c*((c*(-((228:ℕ):E)))+((a*((114:ℕ):E))+(F*(-((6:ℕ):E))))))+((a*((a*(-((18:ℕ):E)))+(F*((42:ℕ):E))))+((r*((72:ℕ):E))+(F*(F*((24:ℕ):E))))))))+((p*((p*((p*(-((72:ℕ):E)))+(c*((252:ℕ):E))))+(c*(c*(-((252:ℕ):E))))))+(c*(c*(c*((72:ℕ):E))))))

#print axioms lostB00

theorem lostB00_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F a₀ c₀ p₀ r₀ F₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) :
    R (lostB00 a c p r F) (lostB00 a₀ c₀ p₀ r₀ F₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 240))) (g.add (g.mul hc (g.nat 486)) (g.add (g.mul ha (g.neg (g.nat 114))) (g.mul hF (g.nat 36)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 228))) (g.add (g.mul ha (g.nat 114)) (g.mul hF (g.neg (g.nat 6)))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 18))) (g.mul hF (g.nat 42)))) (g.add (g.mul hr (g.nat 72)) (g.mul hF (g.mul hF (g.nat 24)))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 72))) (g.mul hc (g.nat 252)))) (g.mul hc (g.mul hc (g.neg (g.nat 252)))))) (g.mul hc (g.mul hc (g.mul hc (g.nat 72))))))

theorem lostB00_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) : lostB00 a c p r F ∈ K :=
  lostB00_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) ha hc hp hr hF

#print axioms lostB00_rel
#print axioms lostB00_mem

def lostB01 (a c p : E) : E :=
  ((p*(-((72:ℕ):E)))+((c*((36:ℕ):E))+(a*(-((180:ℕ):E)))))

#print axioms lostB01

theorem lostB01_rel {R : E → E → Prop} (g : Closed R)
    {a c p a₀ c₀ p₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) :
    R (lostB01 a c p) (lostB01 a₀ c₀ p₀) :=
  (g.add (g.mul hp (g.neg (g.nat 72))) (g.add (g.mul hc (g.nat 36)) (g.mul ha (g.neg (g.nat 180)))))

theorem lostB01_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) : lostB01 a c p ∈ K :=
  lostB01_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) ha hc hp

#print axioms lostB01_rel
#print axioms lostB01_mem

def lostA10 (a c p r F : E) : E :=
  ((p*((p*((p*((8:ℕ):E))+((c*(-((20:ℕ):E)))+((a*((6:ℕ):E))+(F*(-((2:ℕ):E)))))))+((c*((c*((10:ℕ):E))+((a*(-((6:ℕ):E)))+(F*((2:ℕ):E)))))+((a*((a*((6:ℕ):E))+(F*((6:ℕ):E))))+((r*(-((6:ℕ):E)))+(F*(F*(-((2:ℕ):E)))))))))+((a*((c*((c*(-((3:ℕ):E)))+((a*(-((3:ℕ):E)))+(F*(-((15:ℕ):E))))))+((F*((a*(-((3:ℕ):E)))+(F*(-((3:ℕ):E)))))+(r*((3:ℕ):E)))))+((r*((c*((6:ℕ):E))+(F*((6:ℕ):E))))+((c*(c*(c*((2:ℕ):E))))+(F*(F*(F*((2:ℕ):E))))))))

#print axioms lostA10

theorem lostA10_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F a₀ c₀ p₀ r₀ F₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) :
    R (lostA10 a c p r F) (lostA10 a₀ c₀ p₀ r₀ F₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 8)) (g.add (g.mul hc (g.neg (g.nat 20))) (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.neg (g.nat 2))))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 10)) (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.nat 2))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.nat 6)))) (g.add (g.mul hr (g.neg (g.nat 6))) (g.mul hF (g.mul hF (g.neg (g.nat 2))))))))) (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 3))) (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 15)))))) (g.add (g.mul hF (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 3))))) (g.mul hr (g.nat 3))))) (g.add (g.mul hr (g.add (g.mul hc (g.nat 6)) (g.mul hF (g.nat 6)))) (g.add (g.mul hc (g.mul hc (g.mul hc (g.nat 2)))) (g.mul hF (g.mul hF (g.mul hF (g.nat 2))))))))

theorem lostA10_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) : lostA10 a c p r F ∈ K :=
  lostA10_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) ha hc hp hr hF

#print axioms lostA10_rel
#print axioms lostA10_mem

def lostA11 (c p F : E) : E :=
  ((p*((12:ℕ):E))+((c*(-((6:ℕ):E)))+(F*(-((6:ℕ):E)))))

#print axioms lostA11

theorem lostA11_rel {R : E → E → Prop} (g : Closed R)
    {c p F c₀ p₀ F₀ : E}
    (hc : R c c₀) (hp : R p p₀) (hF : R F F₀) :
    R (lostA11 c p F) (lostA11 c₀ p₀ F₀) :=
  (g.add (g.mul hp (g.nat 12)) (g.add (g.mul hc (g.neg (g.nat 6))) (g.mul hF (g.neg (g.nat 6)))))

theorem lostA11_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {c p F : E}
    (hc : c ∈ K) (hp : p ∈ K) (hF : F ∈ K) : lostA11 c p F ∈ K :=
  lostA11_rel (closed_mem K) (c₀ := c) (p₀ := p) (F₀ := F) hc hp hF

#print axioms lostA11_rel
#print axioms lostA11_mem

def lostB10 (a c p r F t : E) : E :=
  ((p*((p*((p*((p*(-((96:ℕ):E)))+((c*((336:ℕ):E))+((a*(-((248:ℕ):E)))+(F*((24:ℕ):E))))))+((c*((c*(-((384:ℕ):E)))+((a*((612:ℕ):E))+(F*(-((144:ℕ):E))))))+((a*((a*(-((132:ℕ):E)))+(F*((48:ℕ):E))))+((r*((24:ℕ):E))+(F*(F*((12:ℕ):E))))))))+((c*((c*((c*((180:ℕ):E))+((a*(-((384:ℕ):E)))+(F*((192:ℕ):E)))))+((a*((a*(-((102:ℕ):E)))+(F*(-((54:ℕ):E)))))+((r*((24:ℕ):E))+(F*(F*((60:ℕ):E)))))))+((a*((a*((a*((162:ℕ):E))+(F*(-((210:ℕ):E)))))+((r*((48:ℕ):E))+(F*(F*(-((12:ℕ):E)))))))+((t*((48:ℕ):E))+(r*(F*((48:ℕ):E))))))))+((c*((c*((c*((c*(-((36:ℕ):E)))+((a*((38:ℕ):E))+(F*(-((72:ℕ):E))))))+((a*((a*((234:ℕ):E))+(F*((54:ℕ):E))))+((r*(-((48:ℕ):E)))+(F*(F*(-((60:ℕ):E))))))))+((a*((a*((a*(-((180:ℕ):E)))+(F*((234:ℕ):E))))+((r*(-((48:ℕ):E)))+(F*(F*((96:ℕ):E))))))+((t*(-((48:ℕ):E)))+(r*(F*(-((48:ℕ):E))))))))+((F*((a*((a*((a*(-((180:ℕ):E)))+(F*((180:ℕ):E))))+((r*(-((96:ℕ):E)))+(F*(F*(-((4:ℕ):E)))))))+((F*((r*(-((72:ℕ):E)))+(F*(F*(-((12:ℕ):E))))))+(t*(-((48:ℕ):E))))))+((r*((r*(-((36:ℕ):E)))+(a*(a*((360:ℕ):E)))))+(t*(a*((192:ℕ):E)))))))

#print axioms lostB10

theorem lostB10_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F t a₀ c₀ p₀ r₀ F₀ t₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (ht : R t t₀) :
    R (lostB10 a c p r F t) (lostB10 a₀ c₀ p₀ r₀ F₀ t₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 96))) (g.add (g.mul hc (g.nat 336)) (g.add (g.mul ha (g.neg (g.nat 248))) (g.mul hF (g.nat 24)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 384))) (g.add (g.mul ha (g.nat 612)) (g.mul hF (g.neg (g.nat 144)))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 132))) (g.mul hF (g.nat 48)))) (g.add (g.mul hr (g.nat 24)) (g.mul hF (g.mul hF (g.nat 12)))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 180)) (g.add (g.mul ha (g.neg (g.nat 384))) (g.mul hF (g.nat 192))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 102))) (g.mul hF (g.neg (g.nat 54))))) (g.add (g.mul hr (g.nat 24)) (g.mul hF (g.mul hF (g.nat 60))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.nat 162)) (g.mul hF (g.neg (g.nat 210))))) (g.add (g.mul hr (g.nat 48)) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))) (g.add (g.mul ht (g.nat 48)) (g.mul hr (g.mul hF (g.nat 48)))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 36))) (g.add (g.mul ha (g.nat 38)) (g.mul hF (g.neg (g.nat 72)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 234)) (g.mul hF (g.nat 54)))) (g.add (g.mul hr (g.neg (g.nat 48))) (g.mul hF (g.mul hF (g.neg (g.nat 60)))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 180))) (g.mul hF (g.nat 234)))) (g.add (g.mul hr (g.neg (g.nat 48))) (g.mul hF (g.mul hF (g.nat 96)))))) (g.add (g.mul ht (g.neg (g.nat 48))) (g.mul hr (g.mul hF (g.neg (g.nat 48)))))))) (g.add (g.mul hF (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 180))) (g.mul hF (g.nat 180)))) (g.add (g.mul hr (g.neg (g.nat 96))) (g.mul hF (g.mul hF (g.neg (g.nat 4))))))) (g.add (g.mul hF (g.add (g.mul hr (g.neg (g.nat 72))) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))) (g.mul ht (g.neg (g.nat 48)))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 36))) (g.mul ha (g.mul ha (g.nat 360))))) (g.mul ht (g.mul ha (g.nat 192)))))))

theorem lostB10_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F t : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (ht : t ∈ K) : lostB10 a c p r F t ∈ K :=
  lostB10_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (t₀ := t) ha hc hp hr hF ht

#print axioms lostB10_rel
#print axioms lostB10_mem

def lostB11 (a c p r F : E) : E :=
  ((p*((p*(-((156:ℕ):E)))+((c*((132:ℕ):E))+((a*(-((384:ℕ):E)))+(F*((24:ℕ):E))))))+((c*((c*(-((12:ℕ):E)))+((a*((258:ℕ):E))+(F*(-((24:ℕ):E))))))+((a*((a*(-((450:ℕ):E)))+(F*((96:ℕ):E))))+((r*((72:ℕ):E))+(F*(F*((60:ℕ):E)))))))

#print axioms lostB11

theorem lostB11_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F a₀ c₀ p₀ r₀ F₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) :
    R (lostB11 a c p r F) (lostB11 a₀ c₀ p₀ r₀ F₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 156))) (g.add (g.mul hc (g.nat 132)) (g.add (g.mul ha (g.neg (g.nat 384))) (g.mul hF (g.nat 24)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 12))) (g.add (g.mul ha (g.nat 258)) (g.mul hF (g.neg (g.nat 24)))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 450))) (g.mul hF (g.nat 96)))) (g.add (g.mul hr (g.nat 72)) (g.mul hF (g.mul hF (g.nat 60)))))))

theorem lostB11_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) : lostB11 a c p r F ∈ K :=
  lostB11_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) ha hc hp hr hF

#print axioms lostB11_rel
#print axioms lostB11_mem

def lostA20 (a c p r F t : E) : E :=
  ((c*((p*((p*((p*(-((6:ℕ):E)))+((c*((16:ℕ):E))+((a*(-((3:ℕ):E)))+(F*((6:ℕ):E))))))+((c*((c*(-((14:ℕ):E)))+((a*(-((9:ℕ):E)))+(F*(-((20:ℕ):E))))))+((a*((a*((17:ℕ):E))+(F*((6:ℕ):E))))+((r*(-((28:ℕ):E)))+(F*(F*((4:ℕ):E))))))))+((c*((c*((c*((4:ℕ):E))+((a*((6:ℕ):E))+(F*((14:ℕ):E)))))+((a*((a*(-((4:ℕ):E)))+(F*(-((3:ℕ):E)))))+((r*((14:ℕ):E))+(F*(F*(-((6:ℕ):E))))))))+((a*((a*((a*(-((6:ℕ):E)))+(F*(-((29:ℕ):E)))))+((r*((9:ℕ):E))+(F*(F*(-((3:ℕ):E)))))))+((F*((r*((20:ℕ):E))+(F*(F*((2:ℕ):E)))))+(t*((8:ℕ):E)))))))+((a*((p*((p*((p*((6:ℕ):E))+((a*(-((13:ℕ):E)))+(F*(-((6:ℕ):E))))))+((a*((a*((6:ℕ):E))+(F*((26:ℕ):E))))+((r*(-((15:ℕ):E)))+(F*(F*(-((7:ℕ):E))))))))+((F*((a*((a*(-((6:ℕ):E)))+(F*(-((13:ℕ):E)))))+((r*((25:ℕ):E))+(F*(F*((7:ℕ):E))))))+((t*((8:ℕ):E))+(r*(a*((15:ℕ):E)))))))+((r*((p*((p*((14:ℕ):E))+(F*(-((8:ℕ):E)))))+((r*(-((6:ℕ):E)))+(F*(F*(-((6:ℕ):E)))))))+(t*((p*(-((8:ℕ):E)))+(F*((8:ℕ):E)))))))

#print axioms lostA20

theorem lostA20_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F t a₀ c₀ p₀ r₀ F₀ t₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (ht : R t t₀) :
    R (lostA20 a c p r F t) (lostA20 a₀ c₀ p₀ r₀ F₀ t₀) :=
  (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 6))) (g.add (g.mul hc (g.nat 16)) (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.nat 6)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 14))) (g.add (g.mul ha (g.neg (g.nat 9))) (g.mul hF (g.neg (g.nat 20)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 17)) (g.mul hF (g.nat 6)))) (g.add (g.mul hr (g.neg (g.nat 28))) (g.mul hF (g.mul hF (g.nat 4)))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 4)) (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.nat 14))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 4))) (g.mul hF (g.neg (g.nat 3))))) (g.add (g.mul hr (g.nat 14)) (g.mul hF (g.mul hF (g.neg (g.nat 6)))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.neg (g.nat 29))))) (g.add (g.mul hr (g.nat 9)) (g.mul hF (g.mul hF (g.neg (g.nat 3))))))) (g.add (g.mul hF (g.add (g.mul hr (g.nat 20)) (g.mul hF (g.mul hF (g.nat 2))))) (g.mul ht (g.nat 8))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 6)) (g.add (g.mul ha (g.neg (g.nat 13))) (g.mul hF (g.neg (g.nat 6)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.nat 26)))) (g.add (g.mul hr (g.neg (g.nat 15))) (g.mul hF (g.mul hF (g.neg (g.nat 7)))))))) (g.add (g.mul hF (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.neg (g.nat 13))))) (g.add (g.mul hr (g.nat 25)) (g.mul hF (g.mul hF (g.nat 7)))))) (g.add (g.mul ht (g.nat 8)) (g.mul hr (g.mul ha (g.nat 15))))))) (g.add (g.mul hr (g.add (g.mul hp (g.add (g.mul hp (g.nat 14)) (g.mul hF (g.neg (g.nat 8))))) (g.add (g.mul hr (g.neg (g.nat 6))) (g.mul hF (g.mul hF (g.neg (g.nat 6))))))) (g.mul ht (g.add (g.mul hp (g.neg (g.nat 8))) (g.mul hF (g.nat 8)))))))

theorem lostA20_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F t : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (ht : t ∈ K) : lostA20 a c p r F t ∈ K :=
  lostA20_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (t₀ := t) ha hc hp hr hF ht

#print axioms lostA20_rel
#print axioms lostA20_mem

def lostA21 (a c p r F : E) : E :=
  ((a*((p*((18:ℕ):E))+((c*(-((12:ℕ):E)))+((a*(-((12:ℕ):E)))+(F*(-((30:ℕ):E)))))))+((F*((c*(-((12:ℕ):E)))+(F*((6:ℕ):E))))+(r*((12:ℕ):E))))

#print axioms lostA21

theorem lostA21_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F a₀ c₀ p₀ r₀ F₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) :
    R (lostA21 a c p r F) (lostA21 a₀ c₀ p₀ r₀ F₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.nat 18)) (g.add (g.mul hc (g.neg (g.nat 12))) (g.add (g.mul ha (g.neg (g.nat 12))) (g.mul hF (g.neg (g.nat 30))))))) (g.add (g.mul hF (g.add (g.mul hc (g.neg (g.nat 12))) (g.mul hF (g.nat 6)))) (g.mul hr (g.nat 12))))

theorem lostA21_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) : lostA21 a c p r F ∈ K :=
  lostA21_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) ha hc hp hr hF

#print axioms lostA21_rel
#print axioms lostA21_mem

def lostB20 (a c p r F t : E) : E :=
  ((c*((p*((p*((p*((p*((120:ℕ):E))+((c*(-((372:ℕ):E)))+((a*((388:ℕ):E))+(F*(-((168:ℕ):E)))))))+((c*((c*((408:ℕ):E))+((a*(-((498:ℕ):E)))+(F*((492:ℕ):E)))))+((a*((a*(-((264:ℕ):E)))+(F*(-((600:ℕ):E)))))+((r*((516:ℕ):E))+(F*(F*(-((12:ℕ):E)))))))))+((c*((c*((c*(-((180:ℕ):E)))+((a*((294:ℕ):E))+(F*(-((432:ℕ):E))))))+((a*((a*((414:ℕ):E))+(F*((828:ℕ):E))))+((r*(-((384:ℕ):E)))+(F*(F*((36:ℕ):E)))))))+((a*((a*((a*(-((438:ℕ):E)))+(F*((204:ℕ):E))))+((r*((390:ℕ):E))+(F*(F*((78:ℕ):E))))))+((t*(-((156:ℕ):E)))+(r*(F*(-((396:ℕ):E)))))))))+((a*((a*((c*((c*(-((134:ℕ):E)))+((a*((84:ℕ):E))+(F*(-((66:ℕ):E))))))+((a*((a*((90:ℕ):E))+(F*((582:ℕ):E))))+((r*(-((168:ℕ):E)))+(F*(F*((78:ℕ):E)))))))+((c*((c*((c*(-((64:ℕ):E)))+(F*(-((378:ℕ):E)))))+(r*(-((282:ℕ):E)))))+((F*((r*(-((240:ℕ):E)))+(F*(F*((26:ℕ):E)))))+(t*(-((78:ℕ):E)))))))+((c*((c*((c*((c*((24:ℕ):E))+(F*((108:ℕ):E))))+((r*((84:ℕ):E))+(F*(F*(-((12:ℕ):E)))))))+((t*((12:ℕ):E))+(r*(F*((132:ℕ):E))))))+((F*((F*((r*(-((24:ℕ):E)))+(F*(F*(-((12:ℕ):E))))))+(t*((60:ℕ):E))))+(r*(r*(-((36:ℕ):E)))))))))+((a*((p*((p*((p*((p*(-((120:ℕ):E)))+((a*(-((16:ℕ):E)))+(F*((168:ℕ):E)))))+((a*((a*((354:ℕ):E))+(F*(-((156:ℕ):E)))))+((r*(-((72:ℕ):E)))+(F*(F*((24:ℕ):E)))))))+((a*((a*((a*(-((90:ℕ):E)))+(F*(-((672:ℕ):E)))))+((r*((438:ℕ):E))+(F*(F*((270:ℕ):E))))))+((F*((r*(-((60:ℕ):E)))+(F*(F*(-((60:ℕ):E))))))+(t*((168:ℕ):E))))))+((F*((a*((a*((a*((90:ℕ):E))+(F*((318:ℕ):E))))+((r*(-((528:ℕ):E)))+(F*(F*(-((98:ℕ):E)))))))+((F*((r*((12:ℕ):E))+(F*(F*(-((12:ℕ):E))))))+(t*(-((156:ℕ):E))))))+(a*((t*(-((90:ℕ):E)))+(r*(a*(-((198:ℕ):E)))))))))+((p*((r*((p*((p*(-((216:ℕ):E)))+(F*((192:ℕ):E))))+((r*((72:ℕ):E))+(F*(F*((24:ℕ):E))))))+(t*((p*((144:ℕ):E))+(F*(-((120:ℕ):E)))))))+(t*((r*(-((72:ℕ):E)))+(F*(F*(-((24:ℕ):E)))))))))

#print axioms lostB20

theorem lostB20_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F t a₀ c₀ p₀ r₀ F₀ t₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (ht : R t t₀) :
    R (lostB20 a c p r F t) (lostB20 a₀ c₀ p₀ r₀ F₀ t₀) :=
  (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 120)) (g.add (g.mul hc (g.neg (g.nat 372))) (g.add (g.mul ha (g.nat 388)) (g.mul hF (g.neg (g.nat 168))))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 408)) (g.add (g.mul ha (g.neg (g.nat 498))) (g.mul hF (g.nat 492))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 264))) (g.mul hF (g.neg (g.nat 600))))) (g.add (g.mul hr (g.nat 516)) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 180))) (g.add (g.mul ha (g.nat 294)) (g.mul hF (g.neg (g.nat 432)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 414)) (g.mul hF (g.nat 828)))) (g.add (g.mul hr (g.neg (g.nat 384))) (g.mul hF (g.mul hF (g.nat 36))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 438))) (g.mul hF (g.nat 204)))) (g.add (g.mul hr (g.nat 390)) (g.mul hF (g.mul hF (g.nat 78)))))) (g.add (g.mul ht (g.neg (g.nat 156))) (g.mul hr (g.mul hF (g.neg (g.nat 396))))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 134))) (g.add (g.mul ha (g.nat 84)) (g.mul hF (g.neg (g.nat 66)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 90)) (g.mul hF (g.nat 582)))) (g.add (g.mul hr (g.neg (g.nat 168))) (g.mul hF (g.mul hF (g.nat 78))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 64))) (g.mul hF (g.neg (g.nat 378))))) (g.mul hr (g.neg (g.nat 282))))) (g.add (g.mul hF (g.add (g.mul hr (g.neg (g.nat 240))) (g.mul hF (g.mul hF (g.nat 26))))) (g.mul ht (g.neg (g.nat 78))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 24)) (g.mul hF (g.nat 108)))) (g.add (g.mul hr (g.nat 84)) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))) (g.add (g.mul ht (g.nat 12)) (g.mul hr (g.mul hF (g.nat 132)))))) (g.add (g.mul hF (g.add (g.mul hF (g.add (g.mul hr (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))) (g.mul ht (g.nat 60)))) (g.mul hr (g.mul hr (g.neg (g.nat 36))))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 120))) (g.add (g.mul ha (g.neg (g.nat 16))) (g.mul hF (g.nat 168))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 354)) (g.mul hF (g.neg (g.nat 156))))) (g.add (g.mul hr (g.neg (g.nat 72))) (g.mul hF (g.mul hF (g.nat 24))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 90))) (g.mul hF (g.neg (g.nat 672))))) (g.add (g.mul hr (g.nat 438)) (g.mul hF (g.mul hF (g.nat 270)))))) (g.add (g.mul hF (g.add (g.mul hr (g.neg (g.nat 60))) (g.mul hF (g.mul hF (g.neg (g.nat 60)))))) (g.mul ht (g.nat 168)))))) (g.add (g.mul hF (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.nat 90)) (g.mul hF (g.nat 318)))) (g.add (g.mul hr (g.neg (g.nat 528))) (g.mul hF (g.mul hF (g.neg (g.nat 98))))))) (g.add (g.mul hF (g.add (g.mul hr (g.nat 12)) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))) (g.mul ht (g.neg (g.nat 156)))))) (g.mul ha (g.add (g.mul ht (g.neg (g.nat 90))) (g.mul hr (g.mul ha (g.neg (g.nat 198))))))))) (g.add (g.mul hp (g.add (g.mul hr (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 216))) (g.mul hF (g.nat 192)))) (g.add (g.mul hr (g.nat 72)) (g.mul hF (g.mul hF (g.nat 24)))))) (g.mul ht (g.add (g.mul hp (g.nat 144)) (g.mul hF (g.neg (g.nat 120))))))) (g.mul ht (g.add (g.mul hr (g.neg (g.nat 72))) (g.mul hF (g.mul hF (g.neg (g.nat 24)))))))))

theorem lostB20_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F t : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (ht : t ∈ K) : lostB20 a c p r F t ∈ K :=
  lostB20_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (t₀ := t) ha hc hp hr hF ht

#print axioms lostB20_rel
#print axioms lostB20_mem

def lostB21 (a c p r F t : E) : E :=
  ((c*((p*((p*((24:ℕ):E))+((c*(-((48:ℕ):E)))+((a*((408:ℕ):E))+(F*((168:ℕ):E))))))+((c*((c*((24:ℕ):E))+((a*(-((60:ℕ):E)))+(F*(-((24:ℕ):E))))))+((a*((a*((192:ℕ):E))+(F*(-((36:ℕ):E)))))+((r*((72:ℕ):E))+(F*(F*(-((12:ℕ):E)))))))))+((a*((p*((p*(-((384:ℕ):E)))+((a*(-((552:ℕ):E)))+(F*((360:ℕ):E)))))+((a*((a*((180:ℕ):E))+(F*((660:ℕ):E))))+((r*(-((36:ℕ):E)))+(F*(F*(-((48:ℕ):E))))))))+((r*((p*(-((144:ℕ):E)))+(F*((72:ℕ):E))))+((t*((72:ℕ):E))+(p*(p*(F*(-((72:ℕ):E)))))))))

#print axioms lostB21

theorem lostB21_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F t a₀ c₀ p₀ r₀ F₀ t₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (ht : R t t₀) :
    R (lostB21 a c p r F t) (lostB21 a₀ c₀ p₀ r₀ F₀ t₀) :=
  (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.nat 24)) (g.add (g.mul hc (g.neg (g.nat 48))) (g.add (g.mul ha (g.nat 408)) (g.mul hF (g.nat 168)))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 24)) (g.add (g.mul ha (g.neg (g.nat 60))) (g.mul hF (g.neg (g.nat 24)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 192)) (g.mul hF (g.neg (g.nat 36))))) (g.add (g.mul hr (g.nat 72)) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 384))) (g.add (g.mul ha (g.neg (g.nat 552))) (g.mul hF (g.nat 360))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 180)) (g.mul hF (g.nat 660)))) (g.add (g.mul hr (g.neg (g.nat 36))) (g.mul hF (g.mul hF (g.neg (g.nat 48)))))))) (g.add (g.mul hr (g.add (g.mul hp (g.neg (g.nat 144))) (g.mul hF (g.nat 72)))) (g.add (g.mul ht (g.nat 72)) (g.mul hp (g.mul hp (g.mul hF (g.neg (g.nat 72)))))))))

theorem lostB21_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F t : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (ht : t ∈ K) : lostB21 a c p r F t ∈ K :=
  lostB21_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (t₀ := t) ha hc hp hr hF ht

#print axioms lostB21_rel
#print axioms lostB21_mem

def lostB22 (a F : E) : E :=
  ((a*(-((72:ℕ):E)))+(F*(-((72:ℕ):E))))

#print axioms lostB22

theorem lostB22_rel {R : E → E → Prop} (g : Closed R)
    {a F a₀ F₀ : E}
    (ha : R a a₀) (hF : R F F₀) :
    R (lostB22 a F) (lostB22 a₀ F₀) :=
  (g.add (g.mul ha (g.neg (g.nat 72))) (g.mul hF (g.neg (g.nat 72))))

theorem lostB22_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a F : E}
    (ha : a ∈ K) (hF : F ∈ K) : lostB22 a F ∈ K :=
  lostB22_rel (closed_mem K) (a₀ := a) (F₀ := F) ha hF

#print axioms lostB22_rel
#print axioms lostB22_mem

theorem lost_rank [Algebra ℚ E] [CharZero E] (a c p r F k t d e : E)
    (ht : transverse a c p r F k t (-F^2)) :
    trRank (insert k (range (![a,c,p,r,F,t,d,e] : Fin 8 → E))) < 8 := by
  let ξ : Fin 8 → E := ![a,c,p,r,F,t,d,e]
  let g := closed_tracked ξ
  have sa : tracked ξ a 1 := tracked_input ξ 0
  have sc : tracked ξ c 1 := tracked_input ξ 1
  have sp : tracked ξ p 1 := tracked_input ξ 2
  have sr : tracked ξ r 1 := tracked_input ξ 3
  have sF : tracked ξ F 1 := tracked_input ξ 4
  have st : tracked ξ t 1 := tracked_input ξ 5
  have hlostA00 : tracked ξ (lostA00 a c p F) (-6) := by
    have h := lostA00_rel g sa sc sp sF
    convert h using 1
    norm_num [lostA00]
  have hlostB00 : tracked ξ (lostB00 a c p r F) (168) := by
    have h := lostB00_rel g sa sc sp sr sF
    convert h using 1
    norm_num [lostB00]
  have hlostB01 : tracked ξ (lostB01 a c p) (-216) := by
    have h := lostB01_rel g sa sc sp
    convert h using 1
    norm_num [lostB01]
  have hlostA10 : tracked ξ (lostA10 a c p r F) (-6) := by
    have h := lostA10_rel g sa sc sp sr sF
    convert h using 1
    norm_num [lostA10]
  have hlostA11 : tracked ξ (lostA11 c p F) (0) := by
    have h := lostA11_rel g sc sp sF
    convert h using 1
    norm_num [lostA11]
  have hlostB10 : tracked ξ (lostB10 a c p r F t) (452) := by
    have h := lostB10_rel g sa sc sp sr sF st
    convert h using 1
    norm_num [lostB10]
  have hlostB11 : tracked ξ (lostB11 a c p r F) (-384) := by
    have h := lostB11_rel g sa sc sp sr sF
    convert h using 1
    norm_num [lostB11]
  have hlostA20 : tracked ξ (lostA20 a c p r F t) (22) := by
    have h := lostA20_rel g sa sc sp sr sF st
    convert h using 1
    norm_num [lostA20]
  have hlostA21 : tracked ξ (lostA21 a c p r F) (-30) := by
    have h := lostA21_rel g sa sc sp sr sF
    convert h using 1
    norm_num [lostA21]
  have hlostB20 : tracked ξ (lostB20 a c p r F t) (-432) := by
    have h := lostB20_rel g sa sc sp sr sF st
    convert h using 1
    norm_num [lostB20]
  have hlostB21 : tracked ξ (lostB21 a c p r F t) (816) := by
    have h := lostB21_rel g sa sc sp sr sF st
    convert h using 1
    norm_num [lostB21]
  have hlostB22 : tracked ξ (lostB22 a F) (-144) := by
    have h := lostB22_rel g sa sF
    convert h using 1
    norm_num [lostB22]
  obtain ⟨x,y,hxy,h₀,h₁,h₂⟩ := ht
  refine minor_rank ξ k x y
    hlostA00 hlostB00 hlostB01 hlostA10 hlostA11 hlostB10 hlostB11 hlostA20 hlostA21 hlostB20 hlostB21 hlostB22 hxy ?_ ?_ ?_ ?_
  · convert h₀ using 1
    unfold lostA00 lostB00 lostB01 openA0 openB0
    norm_num;ring
  · convert h₁ using 1
    unfold lostA10 lostA11 lostB10 lostB11 openA1 openB1
    norm_num;ring
  · convert h₂ using 1
    unfold lostA20 lostA21 lostB20 lostB21 lostB22 openA2 openB2
    norm_num;ring
  norm_num [obstruction]

#print axioms lost_rank

def crossA00 (a c p F : E) : E :=
  ((a*((p*((12:ℕ):E))+((c*(-((15:ℕ):E)))+((a*((3:ℕ):E))+(F*(-((6:ℕ):E)))))))+((p*((p*((6:ℕ):E))+(c*(-((18:ℕ):E)))))+(c*(c*((12:ℕ):E)))))

#print axioms crossA00

theorem crossA00_rel {R : E → E → Prop} (g : Closed R)
    {a c p F a₀ c₀ p₀ F₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hF : R F F₀) :
    R (crossA00 a c p F) (crossA00 a₀ c₀ p₀ F₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.nat 12)) (g.add (g.mul hc (g.neg (g.nat 15))) (g.add (g.mul ha (g.nat 3)) (g.mul hF (g.neg (g.nat 6))))))) (g.add (g.mul hp (g.add (g.mul hp (g.nat 6)) (g.mul hc (g.neg (g.nat 18))))) (g.mul hc (g.mul hc (g.nat 12)))))

theorem crossA00_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p F : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hF : F ∈ K) : crossA00 a c p F ∈ K :=
  crossA00_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (F₀ := F) ha hc hp hF

#print axioms crossA00_rel
#print axioms crossA00_mem

def crossB00 (a c p r F G : E) : E :=
  ((a*((p*((p*(-((240:ℕ):E)))+((c*((486:ℕ):E))+((a*(-((114:ℕ):E)))+(F*((36:ℕ):E))))))+((c*((c*(-((228:ℕ):E)))+((a*((114:ℕ):E))+(F*(-((6:ℕ):E))))))+((a*((a*(-((18:ℕ):E)))+(F*((42:ℕ):E))))+((r*((72:ℕ):E))+(G*(-((24:ℕ):E))))))))+((p*((p*((p*(-((72:ℕ):E)))+(c*((252:ℕ):E))))+(c*(c*(-((252:ℕ):E))))))+(c*(c*(c*((72:ℕ):E))))))

#print axioms crossB00

theorem crossB00_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossB00 a c p r F G) (crossB00 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 240))) (g.add (g.mul hc (g.nat 486)) (g.add (g.mul ha (g.neg (g.nat 114))) (g.mul hF (g.nat 36)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 228))) (g.add (g.mul ha (g.nat 114)) (g.mul hF (g.neg (g.nat 6)))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 18))) (g.mul hF (g.nat 42)))) (g.add (g.mul hr (g.nat 72)) (g.mul hG (g.neg (g.nat 24)))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 72))) (g.mul hc (g.nat 252)))) (g.mul hc (g.mul hc (g.neg (g.nat 252)))))) (g.mul hc (g.mul hc (g.mul hc (g.nat 72))))))

theorem crossB00_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossB00 a c p r F G ∈ K :=
  crossB00_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossB00_rel
#print axioms crossB00_mem

def crossB01 (a c p : E) : E :=
  ((p*(-((72:ℕ):E)))+((c*((36:ℕ):E))+(a*(-((180:ℕ):E)))))

#print axioms crossB01

theorem crossB01_rel {R : E → E → Prop} (g : Closed R)
    {a c p a₀ c₀ p₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) :
    R (crossB01 a c p) (crossB01 a₀ c₀ p₀) :=
  (g.add (g.mul hp (g.neg (g.nat 72))) (g.add (g.mul hc (g.nat 36)) (g.mul ha (g.neg (g.nat 180)))))

theorem crossB01_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) : crossB01 a c p ∈ K :=
  crossB01_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) ha hc hp

#print axioms crossB01_rel
#print axioms crossB01_mem

def crossA10 (a c p r F G : E) : E :=
  ((p*((p*((p*((8:ℕ):E))+((c*(-((20:ℕ):E)))+((a*((6:ℕ):E))+(F*(-((2:ℕ):E)))))))+((c*((c*((10:ℕ):E))+((a*(-((6:ℕ):E)))+(F*((2:ℕ):E)))))+((a*((a*((6:ℕ):E))+(F*((6:ℕ):E))))+((r*(-((6:ℕ):E)))+(G*((2:ℕ):E)))))))+((c*((a*((c*(-((3:ℕ):E)))+((a*(-((3:ℕ):E)))+(F*(-((15:ℕ):E))))))+((r*((6:ℕ):E))+((c*(c*((2:ℕ):E)))+((G*(-((2:ℕ):E)))+(F*(F*(-((2:ℕ):E)))))))))+((a*((F*((a*(-((3:ℕ):E)))+(F*(-((4:ℕ):E)))))+((r*((3:ℕ):E))+(G*(-((1:ℕ):E))))))+(F*((r*((6:ℕ):E))+(G*(-((2:ℕ):E))))))))

#print axioms crossA10

theorem crossA10_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossA10 a c p r F G) (crossA10 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 8)) (g.add (g.mul hc (g.neg (g.nat 20))) (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.neg (g.nat 2))))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 10)) (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.nat 2))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.nat 6)))) (g.add (g.mul hr (g.neg (g.nat 6))) (g.mul hG (g.nat 2))))))) (g.add (g.mul hc (g.add (g.mul ha (g.add (g.mul hc (g.neg (g.nat 3))) (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 15)))))) (g.add (g.mul hr (g.nat 6)) (g.add (g.mul hc (g.mul hc (g.nat 2))) (g.add (g.mul hG (g.neg (g.nat 2))) (g.mul hF (g.mul hF (g.neg (g.nat 2))))))))) (g.add (g.mul ha (g.add (g.mul hF (g.add (g.mul ha (g.neg (g.nat 3))) (g.mul hF (g.neg (g.nat 4))))) (g.add (g.mul hr (g.nat 3)) (g.mul hG (g.neg (g.nat 1)))))) (g.mul hF (g.add (g.mul hr (g.nat 6)) (g.mul hG (g.neg (g.nat 2))))))))

theorem crossA10_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossA10 a c p r F G ∈ K :=
  crossA10_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossA10_rel
#print axioms crossA10_mem

def crossA11 (c p F : E) : E :=
  ((p*((12:ℕ):E))+((c*(-((6:ℕ):E)))+(F*(-((6:ℕ):E)))))

#print axioms crossA11

theorem crossA11_rel {R : E → E → Prop} (g : Closed R)
    {c p F c₀ p₀ F₀ : E}
    (hc : R c c₀) (hp : R p p₀) (hF : R F F₀) :
    R (crossA11 c p F) (crossA11 c₀ p₀ F₀) :=
  (g.add (g.mul hp (g.nat 12)) (g.add (g.mul hc (g.neg (g.nat 6))) (g.mul hF (g.neg (g.nat 6)))))

theorem crossA11_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {c p F : E}
    (hc : c ∈ K) (hp : p ∈ K) (hF : F ∈ K) : crossA11 c p F ∈ K :=
  crossA11_rel (closed_mem K) (c₀ := c) (p₀ := p) (F₀ := F) hc hp hF

#print axioms crossA11_rel
#print axioms crossA11_mem

def crossB10 (a c p r F G : E) : E :=
  ((a*((c*((a*((p*(-((54:ℕ):E)))+((c*((66:ℕ):E))+((a*((108:ℕ):E))+(F*((186:ℕ):E))))))+((F*((p*(-((6:ℕ):E)))+((c*((54:ℕ):E))+(F*((30:ℕ):E)))))+((r*(-((120:ℕ):E)))+((p*(p*((348:ℕ):E)))+((c*(c*(-((130:ℕ):E))))+(G*(-((66:ℕ):E)))))))))+((a*((p*((p*(-((12:ℕ):E)))+((a*(-((126:ℕ):E)))+(F*(-((66:ℕ):E))))))+((F*((a*((108:ℕ):E))+(F*((18:ℕ):E))))+((r*(-((120:ℕ):E)))+(G*((6:ℕ):E))))))+((p*((r*((120:ℕ):E))+((p*(p*(-((200:ℕ):E))))+(G*((36:ℕ):E)))))+(F*((r*((24:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*(-((4:ℕ):E)))))))))))+((p*((p*((p*((p*(-((96:ℕ):E)))+((c*((288:ℕ):E))+(F*((24:ℕ):E)))))+((c*((c*(-((240:ℕ):E)))+(F*(-((96:ℕ):E)))))+((r*((72:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*(-((12:ℕ):E)))))))))+(c*((c*((c*((36:ℕ):E))+(F*((96:ℕ):E))))+((r*(-((72:ℕ):E)))+((G*(-((24:ℕ):E)))+(F*(F*((36:ℕ):E)))))))))+((c*(c*((c*((c*((12:ℕ):E))+(F*(-((24:ℕ):E)))))+((G*((48:ℕ):E))+(F*(F*(-((12:ℕ):E))))))))+((r*((r*(-((36:ℕ):E)))+(G*((72:ℕ):E))))+(G*(G*(-((12:ℕ):E))))))))

#print axioms crossB10

theorem crossB10_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossB10 a c p r F G) (crossB10 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul ha (g.add (g.mul hp (g.neg (g.nat 54))) (g.add (g.mul hc (g.nat 66)) (g.add (g.mul ha (g.nat 108)) (g.mul hF (g.nat 186)))))) (g.add (g.mul hF (g.add (g.mul hp (g.neg (g.nat 6))) (g.add (g.mul hc (g.nat 54)) (g.mul hF (g.nat 30))))) (g.add (g.mul hr (g.neg (g.nat 120))) (g.add (g.mul hp (g.mul hp (g.nat 348))) (g.add (g.mul hc (g.mul hc (g.neg (g.nat 130)))) (g.mul hG (g.neg (g.nat 66))))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 12))) (g.add (g.mul ha (g.neg (g.nat 126))) (g.mul hF (g.neg (g.nat 66)))))) (g.add (g.mul hF (g.add (g.mul ha (g.nat 108)) (g.mul hF (g.nat 18)))) (g.add (g.mul hr (g.neg (g.nat 120))) (g.mul hG (g.nat 6)))))) (g.add (g.mul hp (g.add (g.mul hr (g.nat 120)) (g.add (g.mul hp (g.mul hp (g.neg (g.nat 200)))) (g.mul hG (g.nat 36))))) (g.mul hF (g.add (g.mul hr (g.nat 24)) (g.add (g.mul hG (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.neg (g.nat 4))))))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 96))) (g.add (g.mul hc (g.nat 288)) (g.mul hF (g.nat 24))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 240))) (g.mul hF (g.neg (g.nat 96))))) (g.add (g.mul hr (g.nat 72)) (g.add (g.mul hG (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))))) (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 36)) (g.mul hF (g.nat 96)))) (g.add (g.mul hr (g.neg (g.nat 72))) (g.add (g.mul hG (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.nat 36))))))))) (g.add (g.mul hc (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 12)) (g.mul hF (g.neg (g.nat 24))))) (g.add (g.mul hG (g.nat 48)) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))))) (g.add (g.mul hr (g.add (g.mul hr (g.neg (g.nat 36))) (g.mul hG (g.nat 72)))) (g.mul hG (g.mul hG (g.neg (g.nat 12))))))))

theorem crossB10_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossB10 a c p r F G ∈ K :=
  crossB10_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossB10_rel
#print axioms crossB10_mem

def crossB11 (a c p r F G : E) : E :=
  ((p*((p*(-((156:ℕ):E)))+((c*((132:ℕ):E))+((a*(-((240:ℕ):E)))+(F*((24:ℕ):E))))))+((c*((c*(-((12:ℕ):E)))+((a*((114:ℕ):E))+(F*(-((24:ℕ):E))))))+((a*((a*((126:ℕ):E))+(F*(-((48:ℕ):E)))))+((r*((72:ℕ):E))+((G*(-((72:ℕ):E)))+(F*(F*(-((12:ℕ):E)))))))))

#print axioms crossB11

theorem crossB11_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossB11 a c p r F G) (crossB11 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 156))) (g.add (g.mul hc (g.nat 132)) (g.add (g.mul ha (g.neg (g.nat 240))) (g.mul hF (g.nat 24)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 12))) (g.add (g.mul ha (g.nat 114)) (g.mul hF (g.neg (g.nat 24)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 126)) (g.mul hF (g.neg (g.nat 48))))) (g.add (g.mul hr (g.nat 72)) (g.add (g.mul hG (g.neg (g.nat 72))) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))))))

theorem crossB11_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossB11 a c p r F G ∈ K :=
  crossB11_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossB11_rel
#print axioms crossB11_mem

def crossA20 (a c p r F G : E) : E :=
  ((c*((c*((p*((p*(-((8:ℕ):E)))+((c*((10:ℕ):E))+((a*((7:ℕ):E))+(F*(-((4:ℕ):E)))))))+((c*((c*(-((4:ℕ):E)))+((a*(-((6:ℕ):E)))+(F*((6:ℕ):E)))))+((a*((a*((4:ℕ):E))+(F*(-((3:ℕ):E)))))+((r*((6:ℕ):E))+((G*((4:ℕ):E))+(F*(F*(-((2:ℕ):E))))))))))+((a*((p*(p+((a*(-((11:ℕ):E)))+(F*(-((2:ℕ):E))))))+((a*((a*((6:ℕ):E))+(F*(-((1:ℕ):E)))))+((r*(-((19:ℕ):E)))+((G*(-((4:ℕ):E)))+(F*(F*(-((7:ℕ):E)))))))))+((p*((p*((p*((2:ℕ):E))+(F*(-((2:ℕ):E)))))+((r*(-((12:ℕ):E)))+(G*(-((4:ℕ):E))))))+(F*((r*((12:ℕ):E))+(G*(-((2:ℕ):E)))))))))+((a*((p*((p*((p*(-((2:ℕ):E)))+((a*((7:ℕ):E))+(F*((2:ℕ):E)))))+((a*((a*(-((6:ℕ):E)))+(F*((2:ℕ):E))))+((r*((13:ℕ):E))+(G*((3:ℕ):E))))))+((a*((F*((a*((6:ℕ):E))+(F*(-((3:ℕ):E)))))+((r*(-((5:ℕ):E)))+(G*((2:ℕ):E)))))+(F*((r*((5:ℕ):E))+(G*(-((3:ℕ):E))))))))+(r*((r*(-((6:ℕ):E)))+((p*(p*((6:ℕ):E)))+(G*((6:ℕ):E)))))))

#print axioms crossA20

theorem crossA20_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossA20 a c p r F G) (crossA20 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 8))) (g.add (g.mul hc (g.nat 10)) (g.add (g.mul ha (g.nat 7)) (g.mul hF (g.neg (g.nat 4))))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 4))) (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.nat 6))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 4)) (g.mul hF (g.neg (g.nat 3))))) (g.add (g.mul hr (g.nat 6)) (g.add (g.mul hG (g.nat 4)) (g.mul hF (g.mul hF (g.neg (g.nat 2)))))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add hp (g.add (g.mul ha (g.neg (g.nat 11))) (g.mul hF (g.neg (g.nat 2)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.neg (g.nat 1))))) (g.add (g.mul hr (g.neg (g.nat 19))) (g.add (g.mul hG (g.neg (g.nat 4))) (g.mul hF (g.mul hF (g.neg (g.nat 7))))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 2)) (g.mul hF (g.neg (g.nat 2))))) (g.add (g.mul hr (g.neg (g.nat 12))) (g.mul hG (g.neg (g.nat 4)))))) (g.mul hF (g.add (g.mul hr (g.nat 12)) (g.mul hG (g.neg (g.nat 2))))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 2))) (g.add (g.mul ha (g.nat 7)) (g.mul hF (g.nat 2))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 6))) (g.mul hF (g.nat 2)))) (g.add (g.mul hr (g.nat 13)) (g.mul hG (g.nat 3)))))) (g.add (g.mul ha (g.add (g.mul hF (g.add (g.mul ha (g.nat 6)) (g.mul hF (g.neg (g.nat 3))))) (g.add (g.mul hr (g.neg (g.nat 5))) (g.mul hG (g.nat 2))))) (g.mul hF (g.add (g.mul hr (g.nat 5)) (g.mul hG (g.neg (g.nat 3)))))))) (g.mul hr (g.add (g.mul hr (g.neg (g.nat 6))) (g.add (g.mul hp (g.mul hp (g.nat 6))) (g.mul hG (g.nat 6)))))))

theorem crossA20_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossA20 a c p r F G ∈ K :=
  crossA20_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossA20_rel
#print axioms crossA20_mem

def crossA21 (a c p r F G : E) : E :=
  ((a*((p*(-((6:ℕ):E)))+((c*((12:ℕ):E))+((a*((12:ℕ):E))+(F*(-((6:ℕ):E)))))))+((r*((12:ℕ):E))+((c*(F*(-((12:ℕ):E))))+(G*(-((6:ℕ):E))))))

#print axioms crossA21

theorem crossA21_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossA21 a c p r F G) (crossA21 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hp (g.neg (g.nat 6))) (g.add (g.mul hc (g.nat 12)) (g.add (g.mul ha (g.nat 12)) (g.mul hF (g.neg (g.nat 6))))))) (g.add (g.mul hr (g.nat 12)) (g.add (g.mul hc (g.mul hF (g.neg (g.nat 12)))) (g.mul hG (g.neg (g.nat 6))))))

theorem crossA21_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossA21 a c p r F G ∈ K :=
  crossA21_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossA21_rel
#print axioms crossA21_mem

def crossB20 (a c p r F G : E) : E :=
  ((a*((c*((p*((p*((p*(-((8:ℕ):E)))+((c*(-((66:ℕ):E)))+((a*((114:ℕ):E))+(F*(-((252:ℕ):E)))))))+((c*((c*((42:ℕ):E))+((a*(-((63:ℕ):E)))+(F*((468:ℕ):E)))))+((a*((a*(-((24:ℕ):E)))+(F*(-((138:ℕ):E)))))+((r*((570:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*((84:ℕ):E)))))))))+((c*((c*((c*((8:ℕ):E))+((a*((13:ℕ):E))+(F*(-((246:ℕ):E))))))+((a*((a*((12:ℕ):E))+(F*((81:ℕ):E))))+((r*(-((198:ℕ):E)))+((G*(-((18:ℕ):E)))+(F*(F*((18:ℕ):E))))))))+((a*((a*((a*(-((45:ℕ):E)))+(F*((186:ℕ):E))))+((r*((9:ℕ):E))+((G*((35:ℕ):E))+(F*(F*((128:ℕ):E)))))))+(F*((r*(-((270:ℕ):E)))+((G*((12:ℕ):E))+(F*(F*(-((4:ℕ):E)))))))))))+((a*((p*((p*((p*(-((64:ℕ):E)))+((a*((12:ℕ):E))+(F*((84:ℕ):E)))))+((a*((a*((45:ℕ):E))+(F*(-((186:ℕ):E)))))+((r*((36:ℕ):E))+((G*(-((50:ℕ):E)))+(F*(F*(-((8:ℕ):E)))))))))+((F*((a*((a*(-((45:ℕ):E)))+(F*((114:ℕ):E))))+((r*(-((246:ℕ):E)))+((G*((44:ℕ):E))+(F*(F*(-((12:ℕ):E))))))))+(a*((r*((27:ℕ):E))+(G*(-((15:ℕ):E))))))))+((p*((p*((p*((p*((24:ℕ):E))+(F*((48:ℕ):E))))+((r*(-((336:ℕ):E)))+((G*((36:ℕ):E))+(F*(F*(-((36:ℕ):E))))))))+(r*(F*((84:ℕ):E)))))+(r*((r*((180:ℕ):E))+((G*(-((84:ℕ):E)))+(F*(F*((24:ℕ):E))))))))))+((c*((p*((p*((p*((p*(-((24:ℕ):E)))+((c*((72:ℕ):E))+(F*(-((48:ℕ):E))))))+((c*((c*(-((60:ℕ):E)))+(F*((192:ℕ):E))))+((r*((288:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*(-((12:ℕ):E)))))))))+((c*((F*((c*(-((192:ℕ):E)))+(F*((36:ℕ):E))))+((r*(-((360:ℕ):E)))+(G*((48:ℕ):E)))))+(r*(F*(-((216:ℕ):E)))))))+((c*((c*((c*((c*((12:ℕ):E))+(F*((48:ℕ):E))))+((r*((144:ℕ):E))+((G*(-((24:ℕ):E)))+(F*(F*(-((12:ℕ):E))))))))+(r*(F*((72:ℕ):E)))))+((r*(r*((36:ℕ):E)))+(G*(G*(-((12:ℕ):E))))))))+(r*(p*(p*((p*(-((72:ℕ):E)))+(F*((72:ℕ):E))))))))

#print axioms crossB20

theorem crossB20_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossB20 a c p r F G) (crossB20 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 8))) (g.add (g.mul hc (g.neg (g.nat 66))) (g.add (g.mul ha (g.nat 114)) (g.mul hF (g.neg (g.nat 252))))))) (g.add (g.mul hc (g.add (g.mul hc (g.nat 42)) (g.add (g.mul ha (g.neg (g.nat 63))) (g.mul hF (g.nat 468))))) (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 24))) (g.mul hF (g.neg (g.nat 138))))) (g.add (g.mul hr (g.nat 570)) (g.add (g.mul hG (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.nat 84))))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 8)) (g.add (g.mul ha (g.nat 13)) (g.mul hF (g.neg (g.nat 246)))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 12)) (g.mul hF (g.nat 81)))) (g.add (g.mul hr (g.neg (g.nat 198))) (g.add (g.mul hG (g.neg (g.nat 18))) (g.mul hF (g.mul hF (g.nat 18)))))))) (g.add (g.mul ha (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 45))) (g.mul hF (g.nat 186)))) (g.add (g.mul hr (g.nat 9)) (g.add (g.mul hG (g.nat 35)) (g.mul hF (g.mul hF (g.nat 128))))))) (g.mul hF (g.add (g.mul hr (g.neg (g.nat 270))) (g.add (g.mul hG (g.nat 12)) (g.mul hF (g.mul hF (g.neg (g.nat 4))))))))))) (g.add (g.mul ha (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 64))) (g.add (g.mul ha (g.nat 12)) (g.mul hF (g.nat 84))))) (g.add (g.mul ha (g.add (g.mul ha (g.nat 45)) (g.mul hF (g.neg (g.nat 186))))) (g.add (g.mul hr (g.nat 36)) (g.add (g.mul hG (g.neg (g.nat 50))) (g.mul hF (g.mul hF (g.neg (g.nat 8))))))))) (g.add (g.mul hF (g.add (g.mul ha (g.add (g.mul ha (g.neg (g.nat 45))) (g.mul hF (g.nat 114)))) (g.add (g.mul hr (g.neg (g.nat 246))) (g.add (g.mul hG (g.nat 44)) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))))) (g.mul ha (g.add (g.mul hr (g.nat 27)) (g.mul hG (g.neg (g.nat 15)))))))) (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.nat 24)) (g.mul hF (g.nat 48)))) (g.add (g.mul hr (g.neg (g.nat 336))) (g.add (g.mul hG (g.nat 36)) (g.mul hF (g.mul hF (g.neg (g.nat 36)))))))) (g.mul hr (g.mul hF (g.nat 84))))) (g.mul hr (g.add (g.mul hr (g.nat 180)) (g.add (g.mul hG (g.neg (g.nat 84))) (g.mul hF (g.mul hF (g.nat 24)))))))))) (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 24))) (g.add (g.mul hc (g.nat 72)) (g.mul hF (g.neg (g.nat 48)))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 60))) (g.mul hF (g.nat 192)))) (g.add (g.mul hr (g.nat 288)) (g.add (g.mul hG (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))))) (g.add (g.mul hc (g.add (g.mul hF (g.add (g.mul hc (g.neg (g.nat 192))) (g.mul hF (g.nat 36)))) (g.add (g.mul hr (g.neg (g.nat 360))) (g.mul hG (g.nat 48))))) (g.mul hr (g.mul hF (g.neg (g.nat 216))))))) (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.add (g.mul hc (g.nat 12)) (g.mul hF (g.nat 48)))) (g.add (g.mul hr (g.nat 144)) (g.add (g.mul hG (g.neg (g.nat 24))) (g.mul hF (g.mul hF (g.neg (g.nat 12)))))))) (g.mul hr (g.mul hF (g.nat 72))))) (g.add (g.mul hr (g.mul hr (g.nat 36))) (g.mul hG (g.mul hG (g.neg (g.nat 12)))))))) (g.mul hr (g.mul hp (g.mul hp (g.add (g.mul hp (g.neg (g.nat 72))) (g.mul hF (g.nat 72))))))))

theorem crossB20_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossB20 a c p r F G ∈ K :=
  crossB20_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossB20_rel
#print axioms crossB20_mem

def crossB21 (a c p r F G : E) : E :=
  ((a*((c*((p*(-((96:ℕ):E)))+((c*(-((60:ℕ):E)))+((a*((66:ℕ):E))+(F*((180:ℕ):E))))))+((a*((p*(-((156:ℕ):E)))+((a*(-((90:ℕ):E)))+(F*((300:ℕ):E)))))+((r*(-((432:ℕ):E)))+((p*(p*((120:ℕ):E)))+((G*((96:ℕ):E))+(F*(F*(-((60:ℕ):E))))))))))+((c*((p*((p*(-((48:ℕ):E)))+((c*((96:ℕ):E))+(F*((168:ℕ):E)))))+((c*((c*(-((48:ℕ):E)))+(F*(-((24:ℕ):E)))))+(F*(F*(-((12:ℕ):E)))))))+((r*((p*(-((72:ℕ):E)))+(F*((72:ℕ):E))))+(p*(p*(F*(-((72:ℕ):E))))))))

#print axioms crossB21

theorem crossB21_rel {R : E → E → Prop} (g : Closed R)
    {a c p r F G a₀ c₀ p₀ r₀ F₀ G₀ : E}
    (ha : R a a₀) (hc : R c c₀) (hp : R p p₀) (hr : R r r₀) (hF : R F F₀) (hG : R G G₀) :
    R (crossB21 a c p r F G) (crossB21 a₀ c₀ p₀ r₀ F₀ G₀) :=
  (g.add (g.mul ha (g.add (g.mul hc (g.add (g.mul hp (g.neg (g.nat 96))) (g.add (g.mul hc (g.neg (g.nat 60))) (g.add (g.mul ha (g.nat 66)) (g.mul hF (g.nat 180)))))) (g.add (g.mul ha (g.add (g.mul hp (g.neg (g.nat 156))) (g.add (g.mul ha (g.neg (g.nat 90))) (g.mul hF (g.nat 300))))) (g.add (g.mul hr (g.neg (g.nat 432))) (g.add (g.mul hp (g.mul hp (g.nat 120))) (g.add (g.mul hG (g.nat 96)) (g.mul hF (g.mul hF (g.neg (g.nat 60)))))))))) (g.add (g.mul hc (g.add (g.mul hp (g.add (g.mul hp (g.neg (g.nat 48))) (g.add (g.mul hc (g.nat 96)) (g.mul hF (g.nat 168))))) (g.add (g.mul hc (g.add (g.mul hc (g.neg (g.nat 48))) (g.mul hF (g.neg (g.nat 24))))) (g.mul hF (g.mul hF (g.neg (g.nat 12))))))) (g.add (g.mul hr (g.add (g.mul hp (g.neg (g.nat 72))) (g.mul hF (g.nat 72)))) (g.mul hp (g.mul hp (g.mul hF (g.neg (g.nat 72))))))))

theorem crossB21_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a c p r F G : E}
    (ha : a ∈ K) (hc : c ∈ K) (hp : p ∈ K) (hr : r ∈ K) (hF : F ∈ K) (hG : G ∈ K) : crossB21 a c p r F G ∈ K :=
  crossB21_rel (closed_mem K) (a₀ := a) (c₀ := c) (p₀ := p) (r₀ := r) (F₀ := F) (G₀ := G) ha hc hp hr hF hG

#print axioms crossB21_rel
#print axioms crossB21_mem

def crossB22 (a F : E) : E :=
  ((a*((144:ℕ):E))+(F*(-((72:ℕ):E))))

#print axioms crossB22

theorem crossB22_rel {R : E → E → Prop} (g : Closed R)
    {a F a₀ F₀ : E}
    (ha : R a a₀) (hF : R F F₀) :
    R (crossB22 a F) (crossB22 a₀ F₀) :=
  (g.add (g.mul ha (g.nat 144)) (g.mul hF (g.neg (g.nat 72))))

theorem crossB22_mem [Algebra ℚ E] (K : IntermediateField ℚ E) {a F : E}
    (ha : a ∈ K) (hF : F ∈ K) : crossB22 a F ∈ K :=
  crossB22_rel (closed_mem K) (a₀ := a) (F₀ := F) ha hF

#print axioms crossB22_rel
#print axioms crossB22_mem

theorem cross_rank [Algebra ℚ E] [CharZero E] (a c p r F k G d e : E)
    (ht : transverse a c p r F k (planeT a c p r F k G/2) G) :
    trRank (insert k (range (![a,c,p,r,F,G,d,e] : Fin 8 → E))) < 8 := by
  let ξ : Fin 8 → E := ![a,c,p,r,F,G,d,e]
  let g := closed_tracked ξ
  have sa : tracked ξ a 1 := tracked_input ξ 0
  have sc : tracked ξ c 1 := tracked_input ξ 1
  have sp : tracked ξ p 1 := tracked_input ξ 2
  have sr : tracked ξ r 1 := tracked_input ξ 3
  have sF : tracked ξ F 1 := tracked_input ξ 4
  have sG : tracked ξ G 1 := tracked_input ξ 5
  have hcrossA00 : tracked ξ (crossA00 a c p F) (-6) := by
    have h := crossA00_rel g sa sc sp sF
    convert h using 1
    norm_num [crossA00]
  have hcrossB00 : tracked ξ (crossB00 a c p r F G) (120) := by
    have h := crossB00_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossB00]
  have hcrossB01 : tracked ξ (crossB01 a c p) (-216) := by
    have h := crossB01_rel g sa sc sp
    convert h using 1
    norm_num [crossB01]
  have hcrossA10 : tracked ξ (crossA10 a c p r F G) (-12) := by
    have h := crossA10_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossA10]
  have hcrossA11 : tracked ξ (crossA11 c p F) (0) := by
    have h := crossA11_rel g sc sp sF
    convert h using 1
    norm_num [crossA11]
  have hcrossB10 : tracked ξ (crossB10 a c p r F G) (212) := by
    have h := crossB10_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossB10]
  have hcrossB11 : tracked ξ (crossB11 a c p r F G) (-96) := by
    have h := crossB11_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossB11]
  have hcrossA20 : tracked ξ (crossA20 a c p r F G) (-6) := by
    have h := crossA20_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossA20]
  have hcrossA21 : tracked ξ (crossA21 a c p r F G) (6) := by
    have h := crossA21_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossA21]
  have hcrossB20 : tracked ξ (crossB20 a c p r F G) (64) := by
    have h := crossB20_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossB20]
  have hcrossB21 : tracked ξ (crossB21 a c p r F G) (-72) := by
    have h := crossB21_rel g sa sc sp sr sF sG
    convert h using 1
    norm_num [crossB21]
  have hcrossB22 : tracked ξ (crossB22 a F) (72) := by
    have h := crossB22_rel g sa sF
    convert h using 1
    norm_num [crossB22]
  obtain ⟨x,y,hxy,h₀,h₁,h₂⟩ := ht
  refine minor_rank ξ k x y
    hcrossA00 hcrossB00 hcrossB01 hcrossA10 hcrossA11 hcrossB10 hcrossB11 hcrossA20 hcrossA21 hcrossB20 hcrossB21 hcrossB22 hxy ?_ ?_ ?_ ?_
  · convert h₀ using 1
    unfold crossA00 crossB00 crossB01 openA0 openB0
    norm_num;ring
  · convert h₁ using 1
    unfold crossA10 crossA11 crossB10 crossB11 openA1 openB1 planeT
    norm_num;ring
  · convert h₂ using 1
    unfold crossA20 crossA21 crossB20 crossB21 crossB22 openA2 openB2 planeT
    norm_num;ring
  norm_num [obstruction]

#print axioms cross_rank

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
