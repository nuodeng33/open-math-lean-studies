import KSFullMiddle
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval

/-! Four normal coordinates and four spectator coordinates. -/
namespace KSKoszul
open MvPolynomial
noncomputable section

abbrev Local (K : Type*) [Field K] := MvPolynomial (Fin 8) K
variable (K : Type*) [Field K]

def g₀ : Local K × Local K := (X 0,X 1)
def f₀ : Local K × Local K := (X 2,X 3)

def keep (x : Fin 8) : Local K := if x = 0 ∨ x = 1 then 0 else X x
def restrict : Local K →ₐ[K] Local K := aeval (keep K)

theorem linearReg (i j : Fin 8) (h : i ≠ j) :
    Regular ((X i:Local K),X j) (Local K) := by
  constructor
  · intro x e
    change (X i:Local K) * x = 0 at e
    exact (mul_eq_zero.mp e).resolve_left (X_ne_zero _)
  · intro x y e
    have hd : (X i:Local K) ∣ X j * x := ⟨y,e⟩
    have k := (prime_X.dvd_or_dvd hd).resolve_left (fun h' => h (X_dvd_X.mp h'))
    exact k

theorem residueX (i : Fin 8) : restrict K (X i) = keep K i := aeval_X _ _

theorem retract (p : Local K) : ideal (g₀ K) (p - restrict K p) := by
  induction p using MvPolynomial.induction_on with
  | C t =>
    have h : restrict K (C t) = C t := aeval_C _ _
    rw [h,sub_self]
    exact zeroIdeal _
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact ideal_add hp hq
  | mul_X p i hp =>
    rw [map_mul,residueX,keep]
    split
    · rename_i e
      rw [mul_zero,sub_zero]
      rcases e with e|e <;> subst i
      · exact ⟨p,0,by simp [g₀,mul_comm]⟩
      · exact ⟨0,p,by simp [g₀,mul_comm]⟩
    · rw [←sub_mul,mul_comm]
      exact ideal_scale (X i) hp

theorem ker_restrict (p : Local K) : ideal (g₀ K) p ↔ restrict K p = 0 := by
  constructor
  · rintro ⟨a,b,rfl⟩
    simp [g₀,residueX,keep]
  · intro e
    simpa only [e,sub_zero] using retract K p

theorem secondRestrict (x : Local K) :
    restrict K ((f₀ K).1 • x) = (f₀ K).1 • restrict K x ∧
    restrict K ((f₀ K).2 • x) = (f₀ K).2 • restrict K x := by
  simp [f₀,residueX,keep]

theorem polynomialSequence : Sequence (f₀ K) (g₀ K) (Local K) := by
  have h : Regular (f₀ K) (Local K) := linearReg K 2 3 (by decide)
  refine ⟨linearReg K 0 1 (by decide),?_,?_⟩
  · intro x e
    rw [ker_restrict,(secondRestrict K x).1] at e
    exact (ker_restrict K x).mpr (h.first _ e)
  · intro x y e
    rw [ker_restrict,map_sub,(secondRestrict K x).2,(secondRestrict K y).1,sub_eq_zero] at e
    obtain ⟨z,hz⟩ := h.next _ _ e
    refine ⟨z,(ker_restrict K _).mpr ?_⟩
    rw [map_sub,sub_eq_zero]
    have idem : restrict K (restrict K x) = restrict K x := by
      have a := (ker_restrict K _).mp (retract K x)
      rw [map_sub,sub_eq_zero] at a
      exact a.symm
    rw [←idem, hz]

theorem actualResolution (x : Both (Local K)) (h : product (f₀ K) (g₀ K) x = 0) :
    ∃ z : Both (Local K), ∃ t, x = product (f₀ K) (g₀ K) z + bottom (bottom t) :=
  fromCycle (polynomialSequence K) x h

end
end KSKoszul
