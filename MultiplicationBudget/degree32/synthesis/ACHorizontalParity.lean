import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot

namespace MF25.ACHorizontalParity

open Polynomial

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L]

/-- Compare the dimensions of L[X]/(h) over K through L and through K[X]/(p).
The quotient by h need not itself be a field. -/
theorem degree_divides (p : K[X]) (hp : Irreducible p) (h : L[X])
    (hd : h ∣ p.map (algebraMap K L)) :
    p.natDegree ∣ Module.finrank K L * h.natDegree := by
  letI : Fact (Irreducible p) := ⟨hp⟩
  have he : aeval (AdjoinRoot.root h) p = 0 := by
    rw [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_eq_zero]
    exact hd
  let φ := AdjoinRoot.liftHom p (AdjoinRoot.root h) he
  letI := φ.toRingHom.toAlgebra
  haveI : IsScalarTower K (AdjoinRoot p) (AdjoinRoot h) := IsScalarTower.of_algHom φ
  have hL := Module.finrank_mul_finrank K L (AdjoinRoot h)
  have hK := Module.finrank_mul_finrank K (AdjoinRoot p) (AdjoinRoot h)
  have hdim : Module.finrank L (AdjoinRoot h) = h.natDegree :=
    finrank_quotient_span_eq_natDegree
  have pdim : Module.finrank K (AdjoinRoot p) = p.natDegree :=
    finrank_quotient_span_eq_natDegree
  exact ⟨Module.finrank (AdjoinRoot p) (AdjoinRoot h), by
    rw [← hdim, ← pdim, hL, hK]⟩

theorem odd_factor (p : K[X]) (hp : Irreducible p) (heven : Even p.natDegree)
    (h : L[X]) (hd : h ∣ p.map (algebraMap K L)) (ho : Odd h.natDegree) :
    Even (Module.finrank K L) := by
  have hm := (even_iff_two_dvd.mp heven).trans (degree_divides p hp h hd)
  rcases Nat.even_or_odd (Module.finrank K L) with he | he
  · exact he
  · have hodd := Nat.odd_iff.mp (he.mul ho)
    have hzero := Nat.dvd_iff_mod_eq_zero.mp hm
    omega

variable [Algebra K E] [Algebra L E] [IsScalarTower K L E]

/-- Relative algebraic closedness is imposed only on elements of E algebraic over L. -/
theorem descend_monic (hclosed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E))
    (p : K[X]) (hp : p ≠ 0) (g : E[X]) (hg : g.Monic)
    (hd : g ∣ p.map (algebraMap K E)) :
    ∃ h : L[X], h ∣ p.map (algebraMap K L) ∧ h.map (algebraMap L E) = g := by
  let q := p.map (algebraMap K L)
  have hq : q ≠ 0 := by simpa [q] using hp
  rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map] at hd
  have hdiv : g ∣ (q * C q.leadingCoeff⁻¹).map (algebraMap L E) := by
    rw [Polynomial.map_mul]
    exact dvd_mul_of_dvd_left hd _
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map E
    (monic_mul_leadingCoeff_inv hq) hg hdiv
  have hl : g ∈ lifts (algebraMap L E) := by
    apply (lifts_iff_coeff_lifts g).mpr
    intro i
    apply hclosed
    have hi := (lifts_iff_coeff_lifts g).mp hlift i
    rw [← RingHom.coe_range, Subalgebra.range_algebraMap] at hi
    exact (show IsIntegral L (g.coeff i) from hi).isAlgebraic
  obtain ⟨h, he⟩ := (mem_lifts g).mp hl
  refine ⟨h, (map_dvd_map' (algebraMap L E)).mp ?_, he⟩
  rw [he]
  exact hd

omit [Algebra K E] [IsScalarTower K L E] in
/-- Alternative entry point when only descent of this particular factor is known. -/
theorem parity_of_descent [FiniteDimensional K L]
    (p : K[X]) (hp : Irreducible p) (heven : Even p.natDegree)
    (g : E[X]) (ho : Odd g.natDegree)
    (hdesc : ∃ h : L[X], h ∣ p.map (algebraMap K L) ∧ h.map (algebraMap L E) = g) :
    Even (Module.finrank K L) := by
  obtain ⟨h, hh, he⟩ := hdesc
  rw [← he, natDegree_map_eq_of_injective (algebraMap L E).injective] at ho
  exact odd_factor p hp heven h hh ho

theorem horizontal_parity [FiniteDimensional K L]
    (hclosed : ∀ x : E, IsAlgebraic L x → x ∈ Set.range (algebraMap L E))
    (p : K[X]) (hp : Irreducible p) (heven : Even p.natDegree)
    (g : E[X]) (hg : g.Monic) (hd : g ∣ p.map (algebraMap K E)) (ho : Odd g.natDegree) :
    Even (Module.finrank K L) := by
  exact parity_of_descent p hp heven g ho (descend_monic hclosed p hp.ne_zero g hg hd)

#print axioms degree_divides
#print axioms odd_factor
#print axioms descend_monic
#print axioms parity_of_descent
#print axioms horizontal_parity

end MF25.ACHorizontalParity
