module

public import RankCompetition.NR01.TransferScaleKernel

/-! The property of belonging to the real coefficient field is
independent of the chosen primitive power. Consequently a
single choice detects all exceptional products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.Scale
open OddPower RankCompetition.NR01.Odd

variable {n k l : ℕ} {a : ℝ}

def invert (n : ℕ) (P : ℤ[X]) := P.comp (X^(n-1))

lemma invert_eval {z : ℂ} (hn : 0 < n) (hz : z^n = 1) (P : ℤ[X]) :
    aeval z (invert n P) = conj (aeval z P) := by
  have he : z^(n-1) = conj z := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (unit_root hn hz))
    rw [unit_root hn hz,← pow_succ',Nat.sub_add_cancel hn,hz]
  rw [invert,aeval_comp,map_pow,aeval_X,he]
  exact aeval_algHom_apply (starRingEnd ℂ).toIntAlgHom z P

lemma Defined.change (h : Defined n k a) (hn : 0 < n)
    (hk : Nat.Coprime k n) (hl : Nat.Coprime l n) : Defined n l a := by
  obtain ⟨_,P,Q,h₁,_,h₃⟩ := h
  let z := generator n
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hq : aeval z Q ≠ 0 := fun he => h₃ (primitive_relation_pow hn hz hk _ he)
  have hq' : aeval (z^l) Q ≠ 0 := by
    intro he
    obtain ⟨R,hR⟩ := minpoly.isIntegrallyClosed_dvd ((hz.pow_of_coprime l hl).isIntegral hn) he
    apply hq
    rw [hR,← hz.minpoly_eq_pow_coprime hl,map_mul,minpoly.aeval,zero_mul]
  have he : aeval z (P*invert n Q-invert n P*Q) = 0 := by
    rw [map_sub,map_mul,map_mul,invert_eval hn hz.pow_eq_one,invert_eval hn hz.pow_eq_one]
    change aeval z P = _ at h₁
    rw [h₁,map_mul,Complex.conj_ofReal]
    ring
  have he' := primitive_relation_pow hn hz hl _ he
  have hw := (hz.pow_of_coprime l hl).pow_eq_one
  rw [map_sub,map_mul,map_mul,invert_eval hn hw,invert_eval hn hw,sub_eq_zero] at he'
  let x := aeval (z^l) P / aeval (z^l) Q
  have hx : x = conj x := by
    unfold x
    rw [map_div₀]
    exact (div_eq_div_iff hq' (by simpa using hq')).mpr he'
  have ht : (x.re : ℂ) = x := by
    have hh := congrArg Complex.im hx
    rw [Complex.conj_im] at hh
    apply Complex.ext
    · rfl
    rw [Complex.ofReal_im]
    linarith
  exact ⟨x.re,P,Q,h₁,by rw [ht];exact (div_mul_cancel₀ _ hq').symm,hq'⟩

end RankCompetition.NR01.Transfer.Scale
