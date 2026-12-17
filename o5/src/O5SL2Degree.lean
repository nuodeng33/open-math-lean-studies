module

public import O5SL2Generators
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-! An integer trace proof of the lower degree bound. A nontrivial
irreducible has fewer U-fixed coordinates than its dimension. Since the
nonidentity U-elements are conjugate involutions, the difference is a
positive multiple of |U|-1; no simultaneous eigenbasis is needed. -/
open CategoryTheory Finset Matrix
open scoped MatrixGroups
namespace MAIS.O5SL2
noncomputable section

theorem character_integral_of_involution {H : Type} [Group H] (V : FDRep ℂ H)
    (g : H) (hg : g*g = 1) : ∃ z : ℤ, V.character g = (z : ℂ) := by
  let A : Module.End ℂ V := V.ρ g
  let P : Module.End ℂ V := (2:ℂ)⁻¹ • (1+A)
  have hA : A*A=1 := by change V.ρ g * V.ρ g = 1; rw [← map_mul,hg,map_one]
  have hB : (1+A)*(1+A) = (2:ℂ) • (1+A) := by
    rw [mul_add,add_mul,add_mul,one_mul,mul_one,one_mul,hA]
    module
  have hP : IsIdempotentElem P := by
    change ((2:ℂ)⁻¹ • (1+A))*((2:ℂ)⁻¹ • (1+A)) = (2:ℂ)⁻¹ • (1+A)
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,hB,smul_smul]
    norm_num
  have hT := ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hP).trace
  simp only [P,map_smul,map_add,LinearMap.trace_one,smul_eq_mul] at hT
  let n := Module.finrank ℂ (LinearMap.range P)
  let d := Module.finrank ℂ V
  refine ⟨2*(n:ℤ)-(d:ℤ),?_⟩
  push_cast
  change LinearMap.trace ℂ V A = 2*(n:ℂ)-(d:ℂ)
  change (2:ℂ)⁻¹*((d:ℂ)+LinearMap.trace ℂ V A) = (n:ℂ) at hT
  linear_combination 2*hT

private theorem multiplicity_arithmetic (q d f : ℕ) (z : ℤ) (hq : 1 ≤ q) (hfd : f < d)
    (h : (q:ℤ)*f = d+((q:ℤ)-1)*z) : q-1 ≤ d := by
  have hG : (d:ℤ)-f = ((q:ℤ)-1)*(f-z) := by linarith only [h]
  have hq₀ : (0:ℤ) ≤ (q:ℤ)-1 := by omega
  have h₁ : 1 ≤ (f:ℤ)-z := by
    by_contra! hs
    have hz : (f:ℤ)-z ≤ 0 := by omega
    have ht := mul_nonpos_of_nonneg_of_nonpos hq₀ hz
    rw [← hG] at ht
    omega
  have h₂ := mul_le_mul_of_nonneg_left h₁ hq₀
  rw [mul_one,← hG] at h₂
  omega

theorem degree_ge_of_uniform_integer_trace {H : Type} [Group H] [Fintype H]
    (V : FDRep ℂ H) (hNontriv : ¬∀ g, V.ρ g = 1) (z : ℤ)
    (htrace : ∀ g ≠ 1, V.character g = (z:ℂ)) :
    Fintype.card H - 1 ≤ Module.finrank ℂ V := by
  classical
  let q := Fintype.card H
  let d := Module.finrank ℂ V
  let U := Representation.invariants V.ρ
  let f := Module.finrank ℂ U
  have hq : 1 ≤ q := Fintype.card_pos
  have hProper : U < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro hU
    apply hNontriv
    intro g
    apply LinearMap.ext
    intro v
    have hv : v ∈ U := hU ▸ Submodule.mem_top
    exact (Representation.mem_invariants V.ρ v).mp hv g
  have hfd : f < d := by
    simpa only [f,d,finrank_top] using Submodule.finrank_lt_finrank_of_lt hProper
  letI : Invertible (Nat.card H : ℂ) := by
    rw [← Fintype.card_eq_nat_card]
    exact invertibleOfNonzero (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos))
  have hAvg := FDRep.average_char_eq_finrank_invariants V
  rw [← Fintype.card_eq_nat_card] at hAvg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1:H)),FDRep.char_one] at hAvg
  have hS : ∑ g ∈ (Finset.univ : Finset H).erase 1, V.character g = ((q:ℂ)-1)*(z:ℂ) := by
    rw [Finset.sum_congr (g:=fun _ => (z:ℂ)) rfl
      (fun g hg => htrace g (Finset.ne_of_mem_erase hg)),Finset.sum_const,nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ (1:H)),Finset.card_univ]
    change ((q-1:ℕ):ℂ)*(z:ℂ) = _
    rw [Nat.cast_sub hq,Nat.cast_one]
  rw [hS] at hAvg
  have hᵢ : (q:ℂ)*f = d+((q:ℂ)-1)*(z:ℂ) :=
    ((inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.mpr (by omega))).mp hAvg).symm
  exact multiplicity_arithmetic q d f z hq hfd (by exact_mod_cast hᵢ)

section Concrete
variable {K : Type} [Field K] [Fintype K] [CharP K 2]

def upperHom : Multiplicative K →* SL(2,K) where
  toFun a := upper (Multiplicative.toAdd a)
  map_one' := upper_zero
  map_mul' _ _ := upper_add _ _

private theorem nonidentity_trace_uniform (V : FDRep ℂ (SL(2,K))) {t : K} (ht : t ≠ 0) :
    V.character (upper t) = V.character (upper 1) := by
  have hc : (2:K) = 0 := CharP.cast_eq_zero K 2
  have hs : Function.Surjective (fun a : K => a^2) := Finite.surjective_of_injective <| by
    intro a b he
    have h0 : (a-b)^2 = 0 := by linear_combination he+(b^2-a*b)*hc
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
  obtain ⟨a,ha⟩ := hs t
  change a^2=t at ha
  have hA : a ≠ 0 := by
    intro hn
    exact ht (by simpa [hn] using ha.symm)
  have hconj : diagonal a hA * upper (1:K) * (diagonal a hA)⁻¹ = upper t := by
    rw [diagonal_conjugates_upper,mul_one,ha,mul_assoc,mul_inv_cancel,mul_one]
  rw [← hconj,V.char_conj]

theorem trace_degree_SL2 (V : FDRep ℂ (SL(2,K))) (hV : ¬∀ g, V.ρ g = 1) :
    Fintype.card K - 1 ≤ Module.finrank ℂ V := by
  let W := FDRep.of (V.ρ.comp (upperHom (K:=K)))
  have hW : ¬∀ a, W.ρ a = 1 := by
    intro h
    exact hV (trivial_on_group_of_upper V.ρ (fun t => h (Multiplicative.ofAdd t)))
  have h2 : upper (1:K) * upper 1 = 1 := by
    rw [← upper_add,one_add_one_eq_two,show (2:K)=0 from CharP.cast_eq_zero K 2,upper_zero]
  obtain ⟨z,hz⟩ := character_integral_of_involution V (upper 1) h2
  simpa only [Fintype.card_multiplicative,W] using (degree_ge_of_uniform_integer_trace W hW z (by
    intro a ha
    change V.character (upper (Multiplicative.toAdd a)) = (z:ℂ)
    exact (nonidentity_trace_uniform V ha).trans hz))

end Concrete

local instance primeTwoPalomar : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
abbrev F512 := GaloisField 2 9

theorem degree_SL2_F512 (V : FDRep ℂ (SL(2,F512))) (hV : ¬∀ g, V.ρ g = 1) :
    511 ≤ Module.finrank ℂ V := by
  letI : Fintype F512 := Fintype.ofFinite F512
  have H := trace_degree_SL2 V hV
  have hcard : Fintype.card F512 = 512 := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 9 (by decide : 9 ≠ 0)
  simpa [hcard] using H

end
end MAIS.O5SL2
#print axioms MAIS.O5SL2.character_integral_of_involution
#print axioms MAIS.O5SL2.degree_SL2_F512
