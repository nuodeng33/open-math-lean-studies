import KSFinalBlind

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

open Forms
namespace Family
variable {N : Type*} [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (adjoint C hc).ρ (F.E i) = F.E i)
    (hd : Fintype.card I = 9) (hn : Fintype.card N = 32)



open Background

/-- All left and right multipliers commuting with every unmarked even pair,
    plus the skew-form adjoint and ordinary trace followed by the identity. -/
def coefficients (j : I) : Set (Module.End K (Square K N)) :=
  {P | P = (adjoint C hc).ρ ∨ P = (tr K N).smulRight 1 ∨
    ∃ z, F.shared j z ∧ (P = LinearMap.mulLeft K z ∨ P = LinearMap.mulRight K z)}

def zeroReads (j : I) := Algebra.adjoin K (F.coefficients C hc j)

omit [DecidableEq I] [Fintype I] [CharZero K] in
theorem anti_vanish (j : I) (x : Square K N) (h : F.E j*x = -(x*F.E j)) :
    tr K N x = 0 := by
  apply F.trace_odd (tr K N) Matrix.trace_mul_comm j
  apply (F.isUnit j).mul_right_cancel
  rw [F.shift,h,neg_mul]

omit [DecidableEq I] [Fintype I] [CharZero K] in
theorem trace_mem_blind (j : I) (t : Square K N) (ht : t*F.E j = F.E j*t) :
    (tr K N).smulRight 1 ∈ blind K t (F.E j) := by
  intro x _ he
  have ha : F.E j*(t*x) = -(t*x*F.E j) := by
    rw [← mul_assoc,← ht,mul_assoc,he,mul_neg,mul_assoc]
  simp only [LinearMap.smulRight_apply,F.anti_vanish j x he,F.anti_vanish j (t*x) ha,
    zero_smul,mul_zero,zero_mul,neg_zero,true_and]

include hf hd hn

theorem shared_commutes (j : I) (t : Square K N) (ht : t * F.E j = F.E j * t)
    (ht' : ∀ y ∈ F.Z, t*y = y*t) (z : Square K N) (hz : F.shared j z) :
    t*z = z*t ∧ F.E j*z = z*F.E j := by
  obtain ⟨b,hb,c,hc',rfl⟩ := (F.shared_iff C hc hf hd hn j z).mp hz
  have hm (x) (hx : x ∈ F.Z) := (F.τ_fixed j _).mp ((F.mem_Z _).mp hx j)
  constructor
  · rw [mul_add,add_mul,ht' _ hb,← mul_assoc,ht,mul_assoc,ht' _ hc',mul_assoc]
  · rw [mul_add,add_mul,hm _ hb,hm _ hc',← mul_assoc (F.E j) c,hm _ hc']

theorem zero_blind (j : I) (t : Square K N) (ht : t * F.E j = F.E j * t)
    (ht' : ∀ y ∈ F.Z, t*y = y*t) (he : (adjoint C hc).ρ t = t) :
    F.zeroReads C hc j ≤ blind K t (F.E j) := by
  apply Algebra.adjoin_le
  intro P hP
  rcases hP with rfl|rfl|⟨z,hz,h⟩
  · exact adj_mem K _ _ _ he (hf j)
  · exact F.trace_mem_blind j t ht
  obtain ⟨a,b⟩ := F.shared_commutes C hc hf hd hn j t ht ht' z hz
  rcases h with rfl|rfl
  · exact left_mem K _ _ _ a b
  · exact right_mem K _ _ _ a b

end Family

end
end KSFinal
