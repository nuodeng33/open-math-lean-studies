module

public import StructureCompetition.PrefixFamilies.Thin

/-! Degree twenty-four: at most 24 polynomial parameters in the full 25-dimensional target. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
noncomputable section

abbrev Formula := MvPolynomial (Fin 24) ℝ
abbrev slots := Fin 24 → ℝ

def pick (n : Fin 24) : Formula := MvPolynomial.X n
def knob (v : ℝ) : Formula := MvPolynomial.C v

def fill (M N B : ℝ[X]) (a : ℝ) : slots := fun i =>
  if ht : i.val < 12 then M.coeff i.val else
    ![N.coeff 1,N.coeff 2,N.coeff 4,N.coeff 5,N.coeff 6,
      B.coeff 0,B.coeff 1,B.coeff 2,B.coeff 4,B.coeff 5,B.coeff 6,a]
      ⟨i.val-12,by omega⟩

def meanRow (i : ℕ) : Formula :=
  if hi : i < 12 then pick ⟨i,by omega⟩ else if i = 12 then 1 else 0

def lowRow (θ : Parameters) (x₀ x₁ x₂ x₄ x₅ x₆ : Formula) : ℕ → Formula
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => knob θ.u*x₄ + knob θ.v*x₅ + knob θ.w*x₆
  | 4 => x₄
  | 5 => x₅
  | 6 => x₆
  | _+7 => 0

def armRow (θ : Parameters) := lowRow θ 0 (pick 12) (pick 13) (pick 14) (pick 15) (pick 16)
def oldRow (θ : Parameters) := lowRow θ (pick 17) (pick 18) (pick 19) (pick 20) (pick 21) (pick 22)

def squareRow (v : ℕ → Formula) (i : ℕ) : Formula :=
  ∑ k ∈ Finset.antidiagonal i, v k.1 * v k.2

def formula (θ : Parameters) : CoeffFamily 24 25 := fun i =>
  pick 23 * (squareRow meanRow i - squareRow (armRow θ) i + oldRow θ i)

variable {θ : Parameters} {M N B : ℝ[X]} {a : ℝ}

theorem mean_eval (mon : M.Monic) (d : M.natDegree = 12) (i : ℕ) :
    MvPolynomial.eval (fill M N B a) (meanRow i) = M.coeff i := by
  unfold meanRow
  split
  · rename_i hi
    simp [pick,fill,hi]
  split
  · subst i
    rw [map_one,←d,mon.coeff_natDegree]
  rw [map_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem low_eval {P : ℝ[X]} (hp : P ∈ space θ) (x : slots)
    (v₀ v₁ v₂ v₄ v₅ v₆ : Formula)
    (h₀ : MvPolynomial.eval x v₀ = P.coeff 0)
    (h₁ : MvPolynomial.eval x v₁ = P.coeff 1)
    (h₂ : MvPolynomial.eval x v₂ = P.coeff 2)
    (h₄ : MvPolynomial.eval x v₄ = P.coeff 4)
    (h₅ : MvPolynomial.eval x v₅ = P.coeff 5)
    (h₆ : MvPolynomial.eval x v₆ = P.coeff 6)
    (i : ℕ) : MvPolynomial.eval x (lowRow θ v₀ v₁ v₂ v₄ v₅ v₆ i) = P.coeff i := by
  obtain ⟨cap,missingRow⟩ := (mem_space _).mp hp
  match i with
  | 0 => exact h₀
  | 1 => exact h₁
  | 2 => exact h₂
  | 3 =>
    simp only [lowRow,knob,map_add,map_mul,MvPolynomial.eval_C,h₄,h₅,h₆]
    change P.coeff 3 - θ.u*P.coeff 4 - θ.v*P.coeff 5 - θ.w*P.coeff 6 = 0 at missingRow
    linarith
  | 4 => exact h₄
  | 5 => exact h₅
  | 6 => exact h₆
  | _+7 => rw [lowRow,map_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem square_eval {P : ℝ[X]} {x : slots} {v : ℕ → Formula}
    (h : ∀ i, MvPolynomial.eval x (v i) = P.coeff i) (i : ℕ) :
    MvPolynomial.eval x (squareRow v i) = (P^2).coeff i := by
  simp only [pow_two,coeff_mul,squareRow,map_sum,map_mul,h]

theorem formula_eval (mon : M.Monic) (d : M.natDegree = 12)
    (hn : N ∈ space θ) (hz : N.coeff 0 = 0) (hb : B ∈ space θ) (i : Fin 25) :
    MvPolynomial.eval (fill M N B a) (formula θ i) =
      (C a * (M^2-N^2+B)).coeff i := by
  let x := fill M N B a
  have n : ∀ j, MvPolynomial.eval x (armRow θ j) = N.coeff j := by
    apply low_eval hn
    · rw [map_zero,hz]
    all_goals rw [pick,MvPolynomial.eval_X];rfl
  have b : ∀ j, MvPolynomial.eval x (oldRow θ j) = B.coeff j := by
    apply low_eval hb
    all_goals rw [pick,MvPolynomial.eval_X];rfl
  have scalar : MvPolynomial.eval x (pick 23) = a := by rw [pick,MvPolynomial.eval_X];rfl
  rw [formula,map_mul,map_add,map_sub,scalar,square_eval (mean_eval mon d),square_eval n,b,
      coeff_C_mul,coeff_add,coeff_sub]

end
end StructureCompetition.PrefixFamilies
