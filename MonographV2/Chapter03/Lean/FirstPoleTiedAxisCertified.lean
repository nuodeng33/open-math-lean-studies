import FirstPoleTiedQCore
import FirstPoleTiedFix
import FirstPoleTiedAxisStart

/-! Recover the two possible constant patterns from the original first five rows and the inherited square obstruction. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 18000000

open Sparse
variable {K : Type} [Field K] [CharP K 31]

def initialX : Fix := ⟨[0,1,2,6,8],[5]⟩

omit [CharP K 31] in
theorem at_origin (w : Fin 11 → K) (a : w 0=0) (b : w 1=0) (d : w 2=0)
    (t : w 6=0) (c : w 8=0) (x : w 5=1) : initialX.valid (vec 1 1 w) := by
  constructor
  · intro i hi
    simp only [initialX,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact d
    · exact t
    · exact c
  intro i hi
  simp only [initialX,List.mem_singleton] at hi
  subst i
  exact x

omit [CharP K 31] in
theorem initial_row (w : Fin 11 → K) (fix : initialX.valid (vec 1 1 w))
    (h : ∀ j,evalTerms (topTable j) w=0) (i : Fin 11) :
    read (vec 1 1 w) (initialX.result (topData i))=0 := by
  have hb : (topData i).all (fun a => decide (a.1<64^11))=true := by
    have k := topKnown i
    rw [same,Bool.and_eq_true] at k
    exact k.2
  rw [Fix.result_value fix,decode_value _ _ hb]
  exact h i

omit [CharP K 31] in
theorem read_point0 (w : Fin 11 → K) : read (vec 1 1 w) [(0,-1620),(17039360,54)]=(-1620) + 54*w 3*w 4 := by
  change ((-1620:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((54:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_point0

omit [CharP K 31] in
theorem read_point1 (w : Fin 11 → K) : read (vec 1 1 w) [(0,-648),(262144,135),(4398046773248,81),(18014398509481984,-81)]=(-648) + 135*w 3 + 81*w 3*w 7 + (-81)*w 9 := by
  change ((-648:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((135:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))=_
  push_cast
  ring
#print axioms read_point1

omit [CharP K 31] in
theorem read_point2 (w : Fin 11 → K) : read (vec 1 1 w) [(0,-648),(16777216,135),(4398063288320,81),(1152921504606846976,-81)]=(-648) + 135*w 4 + 81*w 4*w 7 + (-81)*w 10 := by
  change ((-648:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((135:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))=_
  push_cast
  ring
#print axioms read_point2

omit [CharP K 31] in
theorem read_point3 (w : Fin 11 → K) : read (vec 1 1 w) [(0,3240),(262144,-675),(16777216,-675),(17039360,108),(4398046511104,-4860),(4398046773248,243),(4398063288320,243),(18014398509481984,405),(1152921504606846976,405)]=3240 + (-675)*w 3 + (-675)*w 4 + 108*w 3*w 4 + (-4860)*w 7 + 243*w 3*w 7 + 243*w 4*w 7 + 405*w 9 + 405*w 10 := by
  change ((3240:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-675:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-675:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((108:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-4860:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((243:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^1*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((243:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((405:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((405:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))))))=_
  push_cast
  ring
#print axioms read_point3

omit [CharP K 31] in
theorem read_point4 (w : Fin 11 → K) : read (vec 1 1 w) [(1170935903116328960,162)]=162*w 9*w 10 := by
  change ((162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_point4

theorem initial_cases (w : Fin 11 → K) (key : initialX.valid (vec 1 1 w))
    (e : ∀ j,evalTerms (topTable j) w=0) (ns : (2*w 3+8)^2≠6) :
    w 7=0 ∧ ((w 3=11 ∧ w 4=14 ∧ w 9=0 ∧ w 10=5) ∨
              (w 3=14 ∧ w 4=11 ∧ w 9=5 ∧ w 10=0)) := by
  have h0 := initial_row w key e 0
  have m0 : initialX.result (topData 0)=[(0,-1620),(17039360,54)] := by decide +kernel
  rw [m0,read_point0] at h0
  have h1 := initial_row w key e 1
  have m1 : initialX.result (topData 1)=[(0,-648),(262144,135),(4398046773248,81),(18014398509481984,-81)] := by decide +kernel
  rw [m1,read_point1] at h1
  have h2 := initial_row w key e 2
  have m2 : initialX.result (topData 2)=[(0,-648),(16777216,135),(4398063288320,81),(1152921504606846976,-81)] := by decide +kernel
  rw [m2,read_point2] at h2
  have h3 := initial_row w key e 3
  have m3 : initialX.result (topData 3)=[(0,3240),(262144,-675),(16777216,-675),(17039360,108),(4398046511104,-4860),(4398046773248,243),(4398063288320,243),(18014398509481984,405),(1152921504606846976,405)] := by decide +kernel
  rw [m3,read_point3] at h3
  have h4 := initial_row w key e 4
  have m4 : initialX.result (topData 4)=[(1170935903116328960,162)] := by decide +kernel
  rw [m4,read_point4] at h4
  have hp : (31:K)=0 := CharP.cast_eq_zero K 31
  apply residue_split (w 3) (w 4) (w 7) (w 9) (w 10) ns
  · linear_combination -4*h0+(7*w 3*w 4-209)*hp
  · linear_combination 18*h1+(-47*w 3*w 7-78*w 3+47*w 9+376)*hp
  · linear_combination 18*h2+(-47*w 4*w 7-78*w 4+47*w 10+376)*hp
  · linear_combination 18*h3+(-62*w 3*w 4-141*w 3*w 7+392*w 3-
      141*w 4*w 7+2822*w 7-235*w 9+392*w 4-235*w 10-1881)*hp
  · linear_combination 9*h4-47*w 9*w 10*hp

#print axioms at_origin
#print axioms initial_row
#print axioms initial_cases
end
end MultiplicationBudget.BReflection.Balanced.Blowup
