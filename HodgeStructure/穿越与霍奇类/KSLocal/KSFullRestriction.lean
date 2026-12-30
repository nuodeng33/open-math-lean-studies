import KSFullQuotient

namespace KSKoszul
open MvPolynomial
noncomputable section

variable (K : Type*) [Field K]

def along (i : Fin 8) : Local K := if i.val < 4 then 0 else X i
def pull : Local K →ₐ[K] Local K := aeval (along K)

theorem pullVariable (i : Fin 8) : pull K (X i) = along K i := aeval_X _ _

theorem pullDifference (p : Local K) :
    combined (f₀ K) (g₀ K) (p-pull K p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have e : pull K (C a) = C a := aeval_C _ _
    rw [e,sub_self]
    exact combinedZero _ _
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact combinedAdd hp hq
  | mul_X p i hp =>
    rw [map_mul,pullVariable,along]
    split
    · rename_i e
      rw [mul_zero,sub_zero]
      fin_cases i <;> simp at e
      · exact ⟨0,0,p,0,by simp [f₀,g₀,mul_comm]⟩
      · exact ⟨0,0,0,p,by simp [f₀,g₀,mul_comm]⟩
      · exact ⟨p,0,0,0,by simp [f₀,g₀,mul_comm]⟩
      · exact ⟨0,p,0,0,by simp [f₀,g₀,mul_comm]⟩
    · rw [←sub_mul]
      exact combinedMap (LinearMap.mulRight (Local K) (X i)) hp

theorem pullZero (p : Local K) : pull K p = 0 ↔ combined (f₀ K) (g₀ K) p := by
  constructor
  · intro e
    simpa only [e,sub_zero] using pullDifference K p
  rintro ⟨a,b,c,d,rfl⟩
  simp [f₀,g₀,pullVariable,along]

def polynomialSupport : Support (f₀ K) (g₀ K) (Local K) :=
   ⟨(pull K).toRingHom,pullZero K⟩

theorem spectator (i : Fin 8) (h : 4 ≤ i.val) : (polynomialSupport K).π (X i) = X i := by
  change pull K (X i) = X i
  rw [pullVariable,along,ite_eq_right (by omega)]

end
end KSKoszul
