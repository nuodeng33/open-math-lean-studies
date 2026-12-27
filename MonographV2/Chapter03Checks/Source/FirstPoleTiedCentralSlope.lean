import FirstPoleTiedCentralAux
import FirstPoleTiedCentralPivot

/-! A common nonzero displacement coefficient in both boundary systems. In the first region the obstruction is an integer combination of the two specialized rows modulo 31. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [Field K] [CharP K 31]

theorem nonzero (m : ℕ) (e : ¬31 ∣ m) : (m:K)≠0 :=
  fun h => e ((CharP.cast_eq_zero_iff K 31 m).mp h)

theorem small_coefficient : (81:K)≠0 := nonzero 81 (by decide)
theorem twice_coefficient : (162:K)≠0 := nonzero 162 (by decide)
theorem large_coefficient : (1620:K)≠0 := nonzero 1620 (by decide)
theorem product_coefficient : (3240:K)≠0 := nonzero 3240 (by decide)

def Region (z : State K) :=
  (z.w 0=1 ∧ z.S=1) ∨ (z.w 2=1 ∧ z.H=1 ∧ z.S=0)

theorem shifts {z : State K} (r : Region z) (base : z.ev I0=0)
    (van : ∀ j,z.ev (slope j)=0) :
    z.w 5=0 ∧ z.w 9=0 ∧ z.w 10=0 := by
  have e4 : z.ev J4=0 := van 4
  have e5 : z.ev J5=0 := van 5
  have e6 : z.ev J6=0 := van 6
  have e7 : z.ev J7=0 := van 7
  rw [split4] at e4
  rw [split5] at e5
  rw [split6] at e6
  refine ⟨?_,(mul_eq_zero.mp e5).resolve_left twice_coefficient,
    (mul_eq_zero.mp e6).resolve_left twice_coefficient⟩
  by_contra h
  have a := (mul_eq_zero.mp ((mul_eq_zero.mp e4).resolve_right h)).resolve_left
    (neg_ne_zero.mpr product_coefficient)
  unfold Region at r
  have b := r.resolve_left (fun j => zero_ne_one (a.symm.trans j.1))
  have d := split7 z
  simp only [e7,base,State.N,a,zero_mul,zero_add,b.2.1,mul_one] at d
  exact (mul_ne_zero (neg_ne_zero.mpr large_coefficient) h) d.symm

theorem nondegenerate {z : State K} (r : Region z) (base : z.ev I0=0)
    (van : ∀ j,z.ev (slope j)=0) :
    ∃ i,z.ev (colM i)≠0 := by
  obtain ⟨x,s,t⟩ := shifts r base van
  by_contra hn
  have hz (i : Fin 3) : z.ev (colM i)=0 := by
    by_contra h
    exact hn ⟨i,h⟩
  have fg : (z.w 3=0 ∧ z.w 4=0) :=
    ⟨(mul_eq_zero.mp ((eval_M8 z.H z.S z.w).symm.trans (show z.ev M8=0 from hz 0))).resolve_left
       small_coefficient,
     (mul_eq_zero.mp ((eval_M9 z.H z.S z.w).symm.trans (show z.ev M9=0 from hz 1))).resolve_left
       small_coefficient⟩
  rcases r with ⟨a,hS⟩|⟨d,hR,hS⟩
  · have zero := (eval_M10 z.H z.S z.w).symm.trans (show z.ev M10=0 from hz 2)
    rw [a,hS,fg.1,fg.2] at zero
    have hR : z.H=5-6*z.w 2 := by
      have k : (1620:K)*(z.H-(5-6*z.w 2))=0 := by linear_combination -zero
      exact sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_left large_coefficient)
    have key : Fix.valid ⟨[3,4,5,9,10],[0,12]⟩ (vec z.H z.S z.w) := by
      constructor
      · intro i hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl|rfl|rfl|rfl
        · exact fg.1
        · exact fg.2
        · exact x
        · exact s
        · exact t
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl
      · exact a
      · exact hS
    have h8 : z.ev J8=0 := van 8
    rw [readI0 z key,hR] at base
    rw [readJ8 z key,hR] at h8
    have hp : (31:K)=0 := CharP.cast_eq_zero K 31
    apply one_ne_zero (α:=K)
    linear_combination
      (-11-2*z.w 2+z.w 2^2)*base+(-12+12*z.w 2)*h8-
      (33257-123120*z.w 2+110808*z.w 2^2-9720*z.w 2^3-9720*z.w 2^4)*hp
  have key : Fix.valid ⟨[4,5,9,10,12],[2,11]⟩ (vec z.H z.S z.w) := by
    constructor
    · intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl
      · exact fg.2
      · exact x
      · exact s
      · exact t
      · exact hS
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl
    · exact d
    · exact hR
  have h9 : z.ev J9=0 := van 9
  rw [readJ9 z key] at h9
  exact product_coefficient h9

#print axioms small_coefficient
#print axioms twice_coefficient
#print axioms large_coefficient
#print axioms product_coefficient
#print axioms shifts
#print axioms nondegenerate
end
end MultiplicationBudget.BReflection.Balanced.Compensated
