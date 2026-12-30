import KSFinalDbSixCost

namespace KSFinal
namespace DoubleSource

open HodgeWidth UniversalSource AnySource

namespace Six

def Weight (f : Axis → ℚ) :=
  ∀ i j, i ≠ j → ∃ u v : ℤ,
   f i + f j = (u:ℚ) ∧ f i - f j = (v:ℚ)

theorem doubled {f : Axis → ℚ} (w : Weight f) :
    ∃ x : Row, Pure x ∧ ∀ i, (x i:ℚ) = 2*f i := by
  have aux : ∀ i, ∃ z : ℤ, (z:ℚ) = 2*f i := by
    intro i
    have ne : ∃ j : Axis, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1,by rw [h]; decide⟩
      exact ⟨0,h⟩
    obtain ⟨j,h⟩ := ne
    obtain ⟨u,v,a,b⟩ := w i j h
    exact ⟨u+v,by push_cast; linarith⟩
  choose x hx using aux
  refine ⟨x,⟨(x 0 % 2).toNat,fun i => ?_⟩,hx⟩
  by_cases e : i = 0
  · subst i
    omega
  obtain ⟨_,v,_,b⟩ := w i 0 e
  have d : x i - x 0 = 2*v := by
    have : (x i:ℚ) - x 0 = 2*(v:ℚ) := by linarith [hx i,hx 0]
    exact_mod_cast this
  omega

/-- For each row take its two opposite signs in the same Weyl block.
Any center, or any contributions from the other factors, cancel. -/
theorem opposite {r d : ℚ} (p : d+r = 1 ∨ d+r = -1)
    (m : d-r = 1 ∨ d-r = -1) : -1 ≤ r ∧ r ≤ 1 := by
  rcases p with p|p <;> rcases m with m|m <;> constructor <;> linarith

def eval (f : Axis → ℚ) (a b c d e g : ℤ) : ℚ :=
  a*f 0 + b*f 1 + c*f 2 + d*f 3 + e*f 4 + g*f 5

def Signed (f : Axis → ℚ) :=
  ∀ a b c d e g : ℤ, Unit a → Unit b → Unit c → Unit d → Unit e → Unit g →
  a*b*c*d*e*g = 1 →
  ∃ h : ℚ, (h + eval f a b c d e g = 1 ∨ h + eval f a b c d e g = -1) ∧
    (h - eval f a b c d e g = 1 ∨ h - eval f a b c d e g = -1)

theorem one_block {f : Axis → ℚ} (p : Weight f) (r : Signed f) :
    ∃ x ∈ rows, ∀ i, (x i:ℚ) = 2*f i := by
  obtain ⟨x,c,e⟩ := doubled p
  refine ⟨x,⟨c,?_⟩,e⟩
  intro a b c d u g pa pb pc pd pu pg eq
  obtain ⟨_,q,w⟩ := r a b c d u g pa pb pc pd pu pg eq
  have h := (opposite q w).2
  have k : (query x a b c d u g : ℚ) ≤ 2 := by
    unfold query
    push_cast
    simp only [e]
    unfold eval at h
    linarith
  exact_mod_cast k

theorem two_blocks {f : Axis → ℚ} (p : Weight f) (r : Signed f)
    (q : ∀ i, ∃ k : ℚ, (k+2*f i = 1 ∨ k+2*f i = -1) ∧
      (k-2*f i = 1 ∨ k-2*f i = -1)) : f = 0 := by
  obtain ⟨x,h,e⟩ := one_block p r
  have hx : x ∈ mixed := by
    refine ⟨h,fun i => ?_⟩
    obtain ⟨_,a,b⟩ := q i
    have := opposite a b
    rw [← e] at this
    exact_mod_cast this
  funext i
  have hi := e i
  rw [inactive hx,Pi.zero_apply,Int.cast_zero] at hi
  rw [Pi.zero_apply]
  linarith

end Six

end DoubleSource
end KSFinal
