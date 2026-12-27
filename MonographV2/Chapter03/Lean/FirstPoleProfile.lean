import FirstPolePivotHigh

/-! The last three parameters in the low-pole dimension count.
The cases below retain the possibility that the small leading
coefficient and its product with the displacement have different orders. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
noncomputable section
set_option maxHeartbeats 1450000
set_option maxRecDepth 16000
variable {E : Type} [Field E] [CharZero E]

/-- Data of the normalized low rows over the residue field. -/
structure Profile (E : Type) where
  core : Fin 27 → E
  chi : E
  p7 : E
  e : E
  z6 : E
  z5 : E
  z3 : E
  q6 : E
  q5 : E
  q3 : E

namespace Profile
variable (p : Profile E)

def entries : Fin 6 → E := ![p.chi,p.p7,p.e,p.z6,p.z5,p.z3]

def covered (D : IntermediateField ℚ E) := ∀ i, p.core i ∈ D

def triangle : Prop := ∀ D : IntermediateField ℚ E,
    p.covered D → p.chi∈D → p.p7∈D → p.e∈D →
    p.q6∈D ∧ p.q5∈D ∧ (p.q3∈D ↔ p.z5∈D)

def finalThree : Prop :=
  ∃ a b c : E, ∀ D : IntermediateField ℚ E, p.covered D →
    a∈D → b∈D → c∈D → ∀ i, p.entries i ∈ D

theorem all_mem {D : IntermediateField ℚ E}
    (h1 : p.chi∈D) (h2 : p.p7∈D) (h3 : p.e∈D)
    (h4 : p.z6∈D) (h5 : p.z5∈D) (h6 : p.z3∈D) :
    ∀ i, p.entries i∈D := by
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

theorem line (a : E) (e : p.e=a*(p.chi-p.core 4*p.core 7))
    (p7 : p.p7=p.core 3*p.e-a*p.e) (z5 : p.z5=0) (z3 : p.z3=p.core 4*p.z6) :
    p.finalThree := by
  refine ⟨p.chi,a,p.z6,?_⟩
  intro D f hc ha h6
  have he : p.e∈D := e.symm ▸ D.mul_mem ha (D.sub_mem hc (D.mul_mem (f 4) (f 7)))
  refine p.all_mem hc ?_ he h6 ?_ ?_
  · rw [p7]
    exact D.sub_mem (D.mul_mem (f 3) he) (D.mul_mem ha he)
  · rw [z5]
    exact D.zero_mem
  rw [z3]
  exact D.mul_mem (f 4) h6

theorem regular (t : p.triangle) (a b : E)
    (e : p.e=0) (p7 : p.p7=0)
    (r6 : p.q6+b*p.z6-a=0) (r5 : p.q5+b*p.z5=0)
    (r3 : p.q3+b*p.z3-a*p.core 4=0) :
    p.finalThree := by
  by_cases hb : b=0
  · subst b
    refine ⟨p.chi,p.z6,p.z3,?_⟩
    intro D f hc h6 h3
    have he : p.e∈D := by rw [e];exact D.zero_mem
    have h7 : p.p7∈D := by rw [p7];exact D.zero_mem
    obtain ⟨q6,_,q⟩ := t D f hc h7 he
    rw [zero_mul,add_zero] at r6 r3
    have ha : a∈D := (sub_eq_zero.mp r6) ▸ q6
    refine p.all_mem hc h7 he h6 (q.mp ?_) h3
    rw [sub_eq_zero.mp r3]
    exact D.mul_mem ha (f 4)
  refine ⟨p.chi,a,b,?_⟩
  intro D f hc ha hb'
  have he : p.e∈D := by rw [e];exact D.zero_mem
  have h7 : p.p7∈D := by rw [p7];exact D.zero_mem
  obtain ⟨q6,q5,q⟩ := t D f hc h7 he
  have solve (x : E) (h : b*x∈D) : x∈D := by
    have z := D.div_mem h hb'
    rwa [mul_div_cancel_left₀ _ hb] at z
  have h5 : p.z5∈D := by
    apply solve
    rw [eq_neg_of_add_eq_zero_right r5]
    exact D.neg_mem q5
  refine p.all_mem hc h7 he (solve _ ?_) h5 (solve _ ?_)
  · rw [show b*p.z6=a-p.q6 by linear_combination r6]
    exact D.sub_mem ha q6
  rw [show b*p.z3=a*p.core 4-p.q3 by linear_combination r3]
  exact D.sub_mem (D.mul_mem ha (f 4)) (q.mpr h5)

theorem plane (b : p.core 4≠0) (h : p.chi=p.core 4*p.core 7)
    (e : p.e=0)
    (z : p.core 4*(p.z3-p.core 4*p.z6)=(p.core 5*p.core 4-p.chi)*p.z5) :
    p.finalThree := by
  refine ⟨p.p7,p.z6,p.z5,?_⟩
  intro D f h7 h6 h5
  have hc : p.chi∈D := by rw [h];exact D.mul_mem (f 4) (f 7)
  refine p.all_mem hc h7 (by rw [e];exact D.zero_mem) h6 h5 ?_
  have h3 : p.core 4*(p.z3-p.core 4*p.z6)∈D := by
    rw [z]
    exact D.mul_mem (D.sub_mem (D.mul_mem (f 5) (f 4)) hc) h5
  have h3' := D.div_mem h3 (f 4)
  rw [mul_div_cancel_left₀ _ b] at h3'
  have ht := D.add_mem h3' (D.mul_mem (f 4) h6)
  rwa [sub_add_cancel] at ht

#print axioms line
#print axioms regular
#print axioms plane
end Profile
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
