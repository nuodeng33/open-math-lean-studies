import SevenOriginalResidual
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact original SEVEN-CONE-44 signed T and nonzero a normalization
of the desired even/odd slots. In particular this includes the negative T
branch in the updated first cone, not merely the positive central scale. -/
def sevenNormSlots (T a : ℝ) (b : Fin 45 → ℝ) (k : Fin 45) : ℝ :=
  if k.val % 2 = 0 then b k * T^(22-k.val/2)
  else a*b k*T^(20-k.val/2)

def sevenNormTau (γ T a : ℝ) : ℝ := γ^2*T^3/a^2
def sevenNormRho (c γ T a : ℝ) : ℝ := -c*sevenNormTau γ T a*T

theorem sevenNorm_relation (T c γ a : ℝ) (ha : a ≠ 0) :
    (C (γ*T^2/a)*X:P)^2 =
      sevenNormTau γ T a • evenGenerator T c + sevenNormRho c γ T a • (1:P) := by
  have hτ : (γ*T^2/a)^2=sevenNormTau γ T a*T := by
    unfold sevenNormTau
    field_simp
  rw [mul_pow, ← Polynomial.C_pow, hτ]
  simp only [evenGenerator, sevenNormRho, smul_eq_C_mul, map_mul, map_neg, mul_one]
  ring

/-- The exact scaled target polynomial in the *same* original X, with no
changed circuit or target degree; free low entries are included. -/
theorem sevenNormSlots_decode (T c γ a : ℝ) (ha : a ≠ 0)
    (b : Fin 45 → ℝ) (h43 : b 43=0) :
    decodeSlots (evenGenerator T c) (C (γ*T^2/a)*X) (sevenNormSlots T a b) =
      T^22 • decodeSlots ((X:P)^2+C c) (C γ*X) b := by
  let Z : P := (X:P)^2+C c
  let U : P := C γ*X
  have hZ : evenGenerator T c=T • Z := by rw [evenGenerator,smul_eq_C_mul]
  have hU : (C (γ*T^2/a)*X:P)=(T^2/a) • U := by
    dsimp [U]
    rw [show γ*T^2/a=(T^2/a)*γ by ring,Polynomial.C_mul,mul_assoc,smul_eq_C_mul]
  rw [hZ,hU]
  unfold decodeSlots
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val%2=0
  · have hsum : 22-k.val/2+k.val/2=22 := by omega
    have hp : T^(22-k.val/2)*T^(k.val/2)=T^22 := by rw [←pow_add,hsum]
    simp only [sevenNormSlots,ite_eq_left hk,slotBasis,mul_one,smul_pow,smul_smul]
    rw [mul_assoc,hp]
    congr 1
    ring
  · by_cases h : k.val=43
    · have he : k=43 := Fin.ext h
      subst k
      simp [sevenNormSlots,h43]
    · have hsum : 20-k.val/2+k.val/2+2=22 := by omega
      have hp : T^(20-k.val/2)*T^(k.val/2)*T^2=T^22 := by rw [←pow_add,←pow_add,hsum]
      simp only [sevenNormSlots,ite_eq_right hk,slotBasis,smul_pow,smul_mul_smul_comm,smul_smul]
      have hscalar : a*b k*T^(20-k.val/2)*(T^(k.val/2)*(T^2/a))=T^22*b k := by
        calc
          _ = (a/a)*b k*(T^(20-k.val/2)*T^(k.val/2)*T^2) := by ring
          _ = _ := by rw [div_self ha,one_mul,hp]; ring
      rw [hscalar]

theorem sevenNormSlots_top (T a Ω : ℝ) (b : Fin 45 → ℝ)
    (htop : b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω) :
    sevenNormSlots T a b 44=1 ∧
    sevenNormSlots T a b 43=0 ∧
    sevenNormSlots T a b 42=0 ∧
    sevenNormSlots T a b 41=a ∧
    sevenNormSlots T a b 39=a*Ω*T := by
  rcases htop with ⟨h44,h43,h42,h41,h39⟩
  norm_num [sevenNormSlots,h44,h43,h42,h41,h39]

/-- All 36 literal residual equations plus the original prefix guards
imply a genuine seven-product evaluation of the unscaled target.
The top slots of the desired target are not separate assumptions on the
physical chart: they follow exactly from the normalized target. -/
theorem sevenNormPhysical (T c γ a Ω : ℝ) (x : Fin 37 → ℝ) (b : Fin 45 → ℝ)
    (hT : T ≠ 0) (ha : a ≠ 0)
    (htop : b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω)
    (hg : g7 (x 0) (x 4) (sevenW x a (a*Ω*T)) (sevenD x) (sevenE x a) ≠ 0)
    (hk : 0 < x 21)
    (heq : ∀ i : Fin 45, sevenActive i.val →
      sevenY x a (a*Ω*T) (sevenNormTau γ T a) (sevenNormRho c γ T a) ⟨i.val,by omega⟩ =
      sevenNormSlots T a b i) :
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b) := by
  have h := seven_original_residual_physical T c (γ*T^2/a)
    (sevenNormTau γ T a) (sevenNormRho c γ T a) a (a*Ω*T) x (sevenNormSlots T a b)
    (sevenNorm_relation T c γ a ha) hg hk (sevenNormSlots_top T a Ω b htop) heq
  rw [sevenNormSlots_decode T c γ a ha b htop.2.1] at h
  have hv := h.scaleOutput ((T^22)⁻¹)
  rw [smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hT),one_smul] at hv
  exact hv

#print axioms sevenNorm_relation
#print axioms sevenNormSlots_decode
#print axioms sevenNormSlots_top
#print axioms sevenNormPhysical
end
end ChapterSixVolume
