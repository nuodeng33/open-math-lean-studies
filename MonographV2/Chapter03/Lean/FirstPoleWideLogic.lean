import FirstPoleWideCounts

/-! Eliminate the common unit ratio algebraically and give explicit two-parameter tests for the three unbounded alternatives. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

section

variable {E : Type} [Field E] [CharZero E] {v w l p : ℕ → E}

structure Vanishing (l p : ℕ → E) : Prop where
  l6 : l 6=0
  l5 : l 5=0
  l3 : l 3=0
  p7 : p 7=0
  p11 : p 11=0

theorem Vanishing.finish (h : Vanishing l p) {D : IntermediateField ℚ E}
    (k : BasisEntries v w l p D) (x : v 3∈D)
    (r : entry v p 6∈D) (s : entry v p 5∈D) (t : entry v p 3∈D) :
    LastEntries v l p D := by
  exact k.recover_p x (by rw [h.l6];exact D.zero_mem)
    (by rw [h.l5];exact D.zero_mem) (by rw [h.l3];exact D.zero_mem)
    (by rw [h.p11];exact D.zero_mem) (by rw [h.p7];exact D.zero_mem) r s t

theorem Vanishing.parallel (h : Vanishing l p) {b : E}
    (x : entry v p 6=b*firstK v w) (y : entry v p 5=b*directionL v w)
    (z : entry v p 3=b*(v 3-2*w 2*w 1)) : two_extra v w l p := by
  refine ⟨v 3,b,?_⟩
  intro D k u j
  obtain ⟨two,m,n⟩ := k.factors
  refine h.finish k u ?_ ?_ ?_
  · rw [x];exact D.mul_mem j m
  · rw [y];exact D.mul_mem j n
  rw [z]
  exact D.mul_mem j (D.sub_mem u (D.mul_mem (D.mul_mem two k.w2) k.w1))

theorem Vanishing.joint (h : Vanishing l p)
    (m : directionH v w=0) (n : joint_entry v w p=0) : two_extra v w l p := by
  refine ⟨entry v p 6,entry v p 5,?_⟩
  intro D k x y
  refine h.finish k (k.recover_v (by rw [m];exact D.zero_mem)) x y ?_
  unfold joint_entry at n
  rw [show entry v p 3=w 2*entry v p 5+w 1*entry v p 6 by linear_combination n]
  exact D.add_mem (D.mul_mem k.w2 y) (D.mul_mem k.w1 x)

theorem Vanishing.projection (h : Vanishing l p)
    (m : directionH v w=0) (a b : E)
    (f : ∀ D : IntermediateField ℚ E, BasisEntries v w l p D →
      v 3∈D → a∈D → b∈D → ∀ i : ℕ, i=6 ∨ i=5 ∨ i=3 → entry v p i∈D) :
    two_extra v w l p := by
  refine ⟨a,b,?_⟩
  intro D k x y
  have z := k.recover_v (by rw [m];exact D.zero_mem)
  have q := f D k z x y
  exact h.finish k z (q 6 (by decide)) (q 5 (by decide)) (q 3 (by decide))

#print axioms Vanishing.parallel
#print axioms Vanishing.joint
#print axioms Vanishing.projection
end

section

variable {E : Type} [Field E] [CharZero E]

theorem unit_angle {q k b h n f g j : E} (q0 : q≠0)
    (ef : k=2*q*f) (eg : b=2*q*g) (ej : h=2*q*j)
    (e7 : k*g+b*f-j+q*n=0)
    (choice : n=0 ∨ (h=0 ∧ f*(2*k*b-h)=k*j)) :
    n=0 ∧ h=2*k*b := by
  have hn : n=0 := by
    rcases choice with z|⟨z,m⟩
    · exact z
    have j0 : j=0 := (mul_eq_zero.mp (ej.symm.trans z)).resolve_left
      (mul_ne_zero two_ne_zero q0)
    rw [j0,z,mul_zero,sub_zero] at m
    have t : k*b=0 := by
      rcases (mul_eq_zero.mp m) with x|x
      · rw [ef,x,mul_zero,zero_mul]
      rw [mul_assoc] at x
      exact (mul_eq_zero.mp x).resolve_left two_ne_zero
    have y : 2*q*(q*n)=0 := by
      linear_combination 2*q*e7+b*ef+k*eg-ej+z-2*t
    have r := (mul_eq_zero.mp y).resolve_left (mul_ne_zero two_ne_zero q0)
    exact (mul_eq_zero.mp r).resolve_left q0
  refine ⟨hn,?_⟩
  rw [hn,mul_zero,add_zero] at e7
  linear_combination ej-2*q*e7-b*ef-k*eg

theorem residual_labels_split {k b h : E} (h0 : h=2*k*b) :
    (24*h-15*k*b=0 → h=0 ∧ k*b=0) ∧
    (24*h-15*k*b≠0 → h≠0 ∧ k≠0 ∧ b≠0) := by
  constructor
  · intro m
    have t : k*b=0 := by linear_combination (m-24*h0)/33
    exact ⟨by linear_combination h0+2*t,t⟩
  intro m
  have t : k*b≠0 := fun e => m (by linear_combination 24*h0+33*e)
  exact ⟨by rw [h0,mul_assoc];exact mul_ne_zero two_ne_zero t,
    fun e => t (by rw [e,zero_mul]),fun e => t (by rw [e,mul_zero])⟩

#print axioms unit_angle
#print axioms residual_labels_split
end

end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
