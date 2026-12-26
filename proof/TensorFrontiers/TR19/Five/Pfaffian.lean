module

public import TensorFrontiers.TR19.Rigidity.Planes

/-! Alternating matrices of size five and their signed principal Pfaffians. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode TensorFrontiers.TR19.Pencil Module
open scoped RealInnerProductSpace Matrix Classical

namespace TensorFrontiers.TR19.Five


abbrev M := Matrix (Fin 5) (Fin 5) ℝ
abbrev V := Fin 5 → ℝ

def skew (A : M) : M := A - Aᵀ

theorem skew_swap (A : M) (i j : Fin 5) : skew A i j = -skew A j i := by
  simp [skew]

def pf (A : M) (i j k l : Fin 5) : ℝ :=
  skew A i j * skew A k l - skew A i k * skew A j l + skew A i l * skew A j k

def kernel (A : M) (i : Fin 5) : ℝ :=
  (-1) ^ i.val * pf A (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) (i.succAbove 3)

theorem kernel_mul (A : M) : skew A *ᵥ kernel A = 0 := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,kernel,pf,skew,
      Fin.succAbove] <;> norm_num <;> ring

theorem pf_swap12 (A : M) (i j k l : Fin 5) : pf A i j k l = -pf A j i k l := by
  simp [pf,skew]
  ring

theorem pf_swap23 (A : M) (i j k l : Fin 5) : pf A i j k l = -pf A i k j l := by
  simp [pf,skew]
  ring

theorem pf_swap34 (A : M) (i j k l : Fin 5) : pf A i j k l = -pf A i j l k := by
  simp [pf,skew]
  ring

theorem pf_sorted {A : M} (hk : kernel A = 0) (i j k l : Fin 5)
    (h : i ≤ j) (g : j ≤ k) (f : k ≤ l) : pf A i j k l = 0 := by
  rcases h.eq_or_lt with rfl|h
  · linarith only [pf_swap12 A i i k l]
  rcases g.eq_or_lt with rfl|g
  · linarith only [pf_swap23 A i j j l]
  rcases f.eq_or_lt with rfl|f
  · linarith only [pf_swap34 A i j k k]
  have hp (r : Fin 5) :
      pf A (r.succAbove 0) (r.succAbove 1) (r.succAbove 2) (r.succAbove 3) = 0 :=
    (mul_eq_zero.mp (show kernel A r = 0 from congrFun hk r)).resolve_left (by
      exact pow_ne_zero _ (by norm_num))
  have he : (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 3) ∨ (i = 0 ∧ j = 1 ∧ k = 2 ∧ l = 4) ∨
      (i = 0 ∧ j = 1 ∧ k = 3 ∧ l = 4) ∨ (i = 0 ∧ j = 2 ∧ k = 3 ∧ l = 4) ∨
      (i = 1 ∧ j = 2 ∧ k = 3 ∧ l = 4) := by omega
  rcases he with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · exact hp 4
  · exact hp 3
  · exact hp 2
  · exact hp 1
  exact hp 0

/-- Vanishing of all five maximal Pfaffians is the Plücker equation on each quadruple. -/
theorem pf_zero {A : M} (h : kernel A = 0) (i j k l : Fin 5) : pf A i j k l = 0 := by
  have a (x y z w : Fin 5) (hx : x ≤ y) (hy : y ≤ z) : pf A x y z w = 0 := by
    rcases le_total z w with h₁|h₁
    · exact pf_sorted h _ _ _ _ hx hy h₁
    rw [pf_swap34]
    rcases le_total y w with h₂|h₂
    · rw [pf_sorted h _ _ _ _ hx h₂ h₁,neg_zero]
    rw [pf_swap23,neg_neg]
    rcases le_total x w with h₃|h₃
    · exact pf_sorted h _ _ _ _ h₃ h₂ hy
    rw [pf_swap12,pf_sorted h _ _ _ _ h₃ hx hy,neg_zero]
  have b (x y z w : Fin 5) (hx : x ≤ y) : pf A x y z w = 0 := by
    rcases le_total y z with h₁|h₁
    · exact a _ _ _ _ hx h₁
    rw [pf_swap23]
    rcases le_total x z with h₂|h₂
    · rw [a _ _ _ _ h₂ h₁,neg_zero]
    rw [pf_swap12,neg_neg]
    exact a _ _ _ _ h₂ hx
  rcases le_total i j with h₁|h₁
  · exact b _ _ _ _ h₁
  rw [pf_swap12,b _ _ _ _ h₁,neg_zero]

end TensorFrontiers.TR19.Five
