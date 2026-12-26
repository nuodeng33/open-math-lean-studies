module

public import RankCompetition.NR01.TransferWedgePressure

/-! At odd order a slack entry is the difference of the real
parts of two roots of unity. An integer polynomial giving twice
the entry also gives its companion after squaring the generator. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Polynomial
open scoped Classical ComplexConjugate

namespace RankCompetition.NR01.Transfer.OddPower
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ}

def generator (n : ℕ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n)

lemma unit_root {z : ℂ} (hn : 0 < n) (hz : z^n = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj', Complex.norm_eq_one_of_pow_eq_one hz hn.ne']
  simp

lemma conj_root {z : ℂ} (hz : z^n = 1) : (conj z)^n = 1 := by
  rw [← map_pow,hz,map_one]

lemma trace_real (z : ℂ) : z + conj z = 2 * (z.re : ℂ) := by
  apply Complex.ext <;> simp
  ring

lemma root_polynomial {z : ℂ} (hn : 0 < n) (hz : z^n = 1) :
    ∃ P : ℤ[X], aeval (generator n) P = 2 * (z.re : ℂ) ∧
      aeval (generator n ^ 2) P = 4 * (z.re : ℂ)^2 - 2 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hζ : IsPrimitiveRoot (generator n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨i,_,hi⟩ := hζ.eq_pow_of_pow_eq_one hz
  obtain ⟨j,_,hj⟩ := hζ.eq_pow_of_pow_eq_one (conj_root hz)
  refine ⟨X^i+X^j,?_,?_⟩
  · rw [map_add,map_pow,map_pow,aeval_X,hi,hj,trace_real]
  rw [map_add,map_pow,map_pow,aeval_X,← pow_mul,← pow_mul,Nat.mul_comm 2 i,
    Nat.mul_comm 2 j,pow_mul,pow_mul,hi,hj]
  have h := congrArg (fun w : ℂ => w^2) (trace_real z)
  linear_combination h - 2 * unit_root hn hz

def opposite [NeZero n] (i : Fin n) := conj (root (mid n)) * root i

lemma opposite_power [NeZero n] (i : Fin n) : (opposite i)^n = 1 := by
  rw [opposite,mul_pow,conj_root (is_root _),is_root,one_mul]

lemma opposite_inj [NeZero n] (hn : 0 < n) : Function.Injective (@opposite n _) := by
  intro i j he
  have hne : conj (root (mid n)) ≠ 0 := by
    intro hz
    have hh := unit_root hn (is_root (mid n))
    rw [hz,mul_zero] at hh
    exact zero_ne_one hh
  exact root_inj n (mul_left_cancel₀ hne he)

lemma mid_cos [NeZero n] (hn : Odd n) :
    (root (mid n)).re = -cos (theta n) ∧ (root (mid n)).im = sin (theta n) := by
  have he : ray (mid n) = Real.pi - theta n := eq_sub_of_add_eq (mid_axis hn)
  rw [root_re,root_im,he,cos_pi_sub,sin_pi_sub]
  exact ⟨rfl,rfl⟩

lemma slack_root [NeZero n] (hn : Odd n) (i j : Fin n) :
    slack n i j = (opposite i * conj (root j)).re - (root (mid n)).re := by
  rw [Feedback.scalar,opposite,axis,cos_add,sin_add]
  simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    (mid_cos hn).1,(mid_cos hn).2,root_re,root_im]
  ring

def companion (n : ℕ) (i j : Fin n) := 2*cos (theta n) - slack n i j

lemma slack_polynomial (hn : Odd n) (i j : Fin n) :
    ∃ P : ℤ[X], aeval (generator n) P = 2 * (slack n i j : ℂ) ∧
      aeval (generator n ^ 2) P =
        -4 * (slack n i j : ℂ) * (companion n i j : ℂ) := by
  let _ : NeZero n := ⟨hn.pos.ne'⟩
  have hz : (opposite i * conj (root j)) ^ n = 1 := by
    rw [mul_pow,opposite_power,conj_root (is_root _),one_mul]
  obtain ⟨P,hp,hp'⟩ := root_polynomial hn.pos hz
  obtain ⟨Q,hq,hq'⟩ := root_polynomial hn.pos (is_root (mid n))
  refine ⟨P-Q,?_,?_⟩
  · rw [map_sub,hp,hq,slack_root hn,Complex.ofReal_sub,mul_sub]
  rw [map_sub,hp',hq',companion,slack_root hn,(mid_cos hn).1]
  push_cast
  ring

end RankCompetition.NR01.Transfer.OddPower
