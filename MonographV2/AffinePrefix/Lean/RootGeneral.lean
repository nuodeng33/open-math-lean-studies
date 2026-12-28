module
public import RootObstruction

/-! Removing the leading-coefficient denominator on the entire degree locus.
The obstruction polynomial depends only on n and h. It works for all register
spaces, choices of monic factors and nonzero leading coefficients at once. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

theorem clear_leading {ι : Type} (i : ι) (p : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (q : MvPolynomial ι ℚ), ∀ x : ι → ℝ, x i ≠ 0 →
      MvPolynomial.aeval x q = x i ^ d *
        MvPolynomial.aeval (fun j => (x i)⁻¹ * x j) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,MvPolynomial.C c,fun x _ => by simp⟩
  | add p r hp hr =>
    obtain ⟨d,q,hq⟩ := hp
    obtain ⟨e,w,hw⟩ := hr
    refine ⟨d+e,MvPolynomial.X i ^ e * q + MvPolynomial.X i ^ d * w,fun x hx => ?_⟩
    simp only [map_add,map_mul,map_pow,MvPolynomial.aeval_X,hq x hx,hw x hx,pow_add]
    ring
  | mul_X p j hp =>
    obtain ⟨d,q,hq⟩ := hp
    refine ⟨d+1,q * MvPolynomial.X j,fun x hx => ?_⟩
    simp only [map_mul,MvPolynomial.aeval_X,hq x hx,pow_succ]
    field_simp

theorem full_equation {n h : ℕ} (hn : 1 < n) (hh : 0 < h) :
    ∃ (d : ℕ) (p : MvPolynomial (Fin (n*h+1)) ℚ),
      p ≠ 0 ∧ MvPolynomial.aeval (slots (n*h) (shifted h n)) p = 1/(n:ℝ) ∧
      (∀ Y : ℝ[X], Y.natDegree = n*h →
        MvPolynomial.aeval (slots (n*h) Y) p = (Y.coeff (n*h)) ^ d *
          residue n h (C ((Y.coeff (n*h))⁻¹) * Y)) ∧
      (∀ a : Frame, a.h = h → ∀ Y ∈ a.level n, Y.natDegree = n*h →
        MvPolynomial.aeval (slots (n*h) Y) p = 0) := by
  let i : Fin (n*h+1) := ⟨n*h,by omega⟩
  obtain ⟨d,p,hp⟩ := clear_leading i (equation n h)
  have explicit (Y : ℝ[X]) (hy : Y.natDegree = n*h) :
      MvPolynomial.aeval (slots (n*h) Y) p = (Y.coeff (n*h)) ^ d *
        residue n h (C ((Y.coeff (n*h))⁻¹) * Y) := by
    have hi : slots (n*h) Y i ≠ 0 := by
      change Y.coeff (n*h) ≠ 0
      rw [← hy,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr (by
        intro he
        rw [he,natDegree_zero] at hy
        exact (Nat.mul_pos (by omega : 0 < n) hh).ne hy)
    have hb := (natDegree_C_mul_le (Y.coeff (n*h))⁻¹ Y).trans hy.le
    rw [hp _ hi,← equation_value n h hb]
    have e : (fun j => (slots (n*h) Y i)⁻¹ * slots (n*h) Y j) =
        slots (n*h) (C ((Y.coeff (n*h))⁻¹) * Y) := by
      funext j
      simp only [slots,coeff_C_mul,i]
    rw [e]
    rfl
  obtain ⟨deg,top⟩ := shifted_head hh hn
  have test := explicit _ deg
  rw [top,one_pow,inv_one,map_one,one_mul,one_mul,shifted_value hh hn] at test
  refine ⟨d,p,?_,test,explicit,?_⟩
  · intro hz
    rw [hz,map_zero] at test
    exact (one_div_ne_zero (by positivity : (n:ℝ) ≠ 0)) test.symm
  intro a he Y hy hd
  rw [explicit _ hd]
  have hm : C ((Y.coeff (n*h))⁻¹) * Y ∈ a.level n := by
    rw [← smul_eq_C_mul]
    exact (a.level n).smul_mem _ hy
  have ht : (C ((Y.coeff (n*h))⁻¹) * Y).coeff (n*a.h) = 1 := by
    rw [he,coeff_C_mul,← hd,coeff_natDegree]
    exact inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr (by
      intro hz
      rw [hz,natDegree_zero] at hd
      exact (Nat.mul_pos (by omega : 0 < n) hh).ne hd))
  have vanish := a.root_residue hn hm ht
  rw [he] at vanish
  rw [vanish,mul_zero]


/-- Original monic version in the notation of the filtration. Its private
parameters are absent from the rational equation. -/
theorem root_obstruction {e n : ℕ} (he : 2 ≤ e) (hn : 1 < n)
    (E : Submodule ℝ ℝ[X]) (h1 : 1 ∈ E) (cap : ∀ p ∈ E, p.natDegree ≤ e)
    (gap : ∀ p ∈ E, p.natDegree ≠ e-1)
    {P Q Y : ℝ[X]} (pE : P ∈ E) (qE : Q ∈ E) (mp : P.Monic) (mq : Q.Monic)
    (dp : P.natDegree = e) (dq : Q.natDegree = e)
    (hy : Y ∈ ∑ i ∈ Finset.range (n+1), (Submodule.span ℝ {P*Q})^(n-i) * E^i)
    (hd : Y.natDegree = n*(2*e)) (hm : Y.Monic) :
    (∃! L : PowerSeries ℝ, PowerSeries.coeff 0 L = 1 ∧ L^n = reversed (n*(2*e)) Y) ∧
    (∀ L : PowerSeries ℝ, PowerSeries.coeff 0 L = 1 → L^n = reversed (n*(2*e)) Y →
      PowerSeries.coeff (2*e+1) L = 0) ∧
    residue n (2*e) Y = 0 ∧
    equation n (2*e) ≠ 0 ∧ MvPolynomial.aeval (slots (n*(2*e)) Y) (equation n (2*e)) = 0 ∧
    ∃ Z : ℝ[X], Z.natDegree = n*(2*e) ∧ Z.Monic ∧
      MvPolynomial.aeval (slots (n*(2*e)) Z) (equation n (2*e)) = 1/(n:ℝ) := by
  let a : Frame := ⟨e,E,P,Q,he,h1,cap,gap,pE,qE,dp ▸ mp.coeff_natDegree,dq ▸ mq.coeff_natDegree⟩
  exact a.root_obstruction hn hy hd hm

#print axioms root_obstruction
#print axioms full_equation
end
end MF25.ChapterSix.RootGeneral
