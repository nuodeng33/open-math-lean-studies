module

public import MAISO6Noncancelling
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-! Original O6 parameterization with counting norms, and the actual MAIS-A6
Fourier reference parameter. Our ball argument only needs the input part of
its norm. The hidden/output split and padded width are literal. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6SquareProbes MAIS.O6Noncancelling Real
variable {p : ℕ} {J : Type}

abbrev Lookup (p : ℕ) := Fin p → ℝ
abbrev Params (J : Type) (p : ℕ) := J → Lookup p × Lookup p × Lookup p
abbrev Output (p : ℕ) := Fin p → Fin p → Fin p → ℝ
def hidden (w : Params J p) (j : J) (a b : Fin p) := ((w j).1 a + (w j).2.1 b)^2
def contribution (w : Params J p) (j : J) (a b c : Fin p) :=
  hidden w j a b * (w j).2.2 c
def output [Fintype J] (w : Params J p) : Output p := fun a b c => ∑ j, contribution w j a b c

def normSq [Fintype J] (w : Params J p) :=
  ∑ j, ∑ a, ((w j).1 a ^ 2 + (w j).2.1 a ^ 2 + (w j).2.2 a ^ 2)

def phase (p k : ℕ) := 2 * π / p * k
def C (k : ℕ) (x : Fin p) := cos (phase p k * x.val)
def S (k : ℕ) (x : Fin p) := sin (phase p k * x.val)

def harmonic (k : ℕ) (f : Lookup p) :=
  ∃ a b c : ℝ, ∀ x : Fin p, f x = a + b*C k x + c*S k x

def singleFrequency (w : Params J p) (j : J) :=
  ∃ k : ℕ, k ≤ (p-1)/2 ∧ harmonic k (w j).1 ∧ harmonic k (w j).2.1

def active (w : Params J p) (j : J) :=
  ∃ a b c, contribution w j a b c ≠ 0

def noncancelling (w : Params J p) :=
  ∀ L : Finset J, L.Nonempty → ∃ a b c, ∑ j ∈ L, contribution w j a b c ≠ 0

def distinctRays (w : Params J p) :=
  ∀ i j : J, ∀ r : ℝ, (∀ a b, hidden w i a b = r * hidden w j a b) → i=j

abbrev FourierSlots (p : ℕ) := Unit ⊕ Fin ((p-1)/2) × Fin 4

def fourier (p : ℕ) : Params (FourierSlots p) p
  | .inl _ => (fun _ => 1/2, fun _ => 1/2, fun z =>
      1/p - 2/p * ∑ n : Fin ((p-1)/2), (C (n.val+1) z + S (n.val+1) z))
  | .inr (n,i) =>
    let k := n.val+1
    ![(C k,C k,fun z => C k z / p),
      (S k,fun z => -S k z,fun z => C k z / p),
      (S k,C k,fun z => S k z / p),
      (C k,S k,fun z => S k z / p)] i

def radius (p : ℕ) := 1 + √(normSq (fourier p))

theorem fourier_width (ho : Odd p) : Fintype.card (FourierSlots p) = 2*p-1 := by
  obtain ⟨k,hk⟩ := ho
  simp only [FourierSlots,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
  omega

private theorem input_budget (ho : Odd p) (z : Fin p) :
    2*(p:ℝ) - 3/2 =
    ∑ j, ((fourier p j).1 z ^ 2 + (fourier p j).2.1 z ^ 2) := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have ht (n : Fin ((p-1)/2)) : (∑ i : Fin 4,
      ((fourier p (.inr (n,i))).1 z ^ 2 + (fourier p (.inr (n,i))).2.1 z ^ 2)) = 4 := by
    simp [Fin.sum_univ_succ,fourier,C,S]
    linear_combination 2 * Real.sin_sq_add_cos_sq (phase p (n.val+1) * z.val)
  rw [Finset.sum_congr rfl (fun n _ => ht n)]
  have hnat : p = 2*((p-1)/2)+1 := by obtain ⟨k,hk⟩ := ho; omega
  have hh : (p:ℝ) = 2*(((p-1)/2:ℕ):ℝ)+1 := by exact_mod_cast hnat
  simp [fourier]
  linarith

/-- The input coordinates alone put the base fit strictly inside the given
Fourier radius. No substitution of a different radius or normalisation. -/
theorem radius_slack (hp : 3 ≤ p) (ho : Odd p) : 2*(p:ℝ)^2 < (radius p)^2 := by
  have h1 : 2*(p:ℝ)^2 - 3*p/2 ≤ normSq (fourier p) := by
    unfold normSq
    rw [Finset.sum_comm]
    calc
      _ = ∑ _z : Fin p, (2*(p:ℝ) - 3/2) := by simp; ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [input_budget ho z]
        exact Finset.sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)
  have h2 : 3 ≤ (p:ℝ) := by exact_mod_cast hp
  have h3 : (p:ℝ)^2 ≤ normSq (fourier p) := by nlinarith
  have h4 := (Real.le_sqrt (by positivity : 0 ≤ (p:ℝ)) ((sq_nonneg _).trans h3)).mpr h3
  unfold radius
  nlinarith [Real.sq_sqrt ((sq_nonneg _).trans h3)]

#print axioms fourier_width
#print axioms radius_slack
end
end MAIS.O6
