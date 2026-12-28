module

public import BudgetAsymptotics.Gates

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

def Prefix (V : Space ℝ) (n : ℕ) : Prop :=
  ∀ f : ℕ → ℝ, ∃ p ∈ V, ∀ k < n, p.coeff k = f k

/-- A certified first nonzero coefficient. -/
def Starts (p : ℝ[X]) (n : ℕ) : Prop :=
  (∀ k < n, p.coeff k = 0) ∧ p.coeff n ≠ 0

variable {V W : Space ℝ} {n b : ℕ}

theorem Prefix.extend (old : Prefix V n) (incl : V ≤ W)
    (next : ∀ i < b, ∃ p ∈ W, Starts p (n+i)) : Prefix W (n+b) := by
  intro f
  have fill (j : ℕ) (hj : j ≤ b) : ∃ p ∈ W, ∀ k < n+j, p.coeff k = f k := by
    induction j with
    | zero =>
      obtain ⟨p,hp,he⟩ := old f
      exact ⟨p,incl hp,he⟩
    | succ j ih =>
      obtain ⟨p,hp,he⟩ := ih (by omega)
      obtain ⟨q,hq,hz,hne⟩ := next j hj
      let c := (f (n+j) - p.coeff (n+j)) / q.coeff (n+j)
      refine ⟨p+c • q,W.add_mem hp (W.smul_mem _ hq),fun k hk => ?_⟩
      rw [coeff_add,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul]
      rcases lt_or_eq_of_le (show k ≤ n+j by omega) with lt|rfl
      · rw [he k lt,hz k lt,mul_zero,add_zero]
      · rw [show c*q.coeff (n+j) = f (n+j) - p.coeff (n+j) from div_mul_cancel₀ _ hne]
        ring
  exact fill _ le_rfl

theorem Prefix.starts (h : Prefix V n) {i : ℕ} (hi : i < n) :
    ∃ p ∈ V, Starts p i := by
  obtain ⟨p,hp,he⟩ := h (fun k => if k=i then 1 else 0)
  refine ⟨p,hp,fun k hk => ?_,?_⟩
  · rw [he k (hk.trans hi),ite_eq_right hk.ne]
  · rw [he i hi,ite_eq_left rfl]
    exact one_ne_zero

lemma Starts.monomial (i : ℕ) : Starts (X^i) i := by
  simp only [Starts,coeff_X_pow,↓reduceIte]
  exact ⟨fun _ hk => ite_eq_right hk.ne,one_ne_zero⟩

lemma Starts.shift {p : ℝ[X]} (h : Starts p n) (a : ℕ) : Starts (X^a * p) (a+n) := by
  constructor
  · intro k hk
    rw [coeff_X_pow_mul']
    split
    · exact h.1 _ (by omega)
    · rfl
  · rw [Nat.add_comm,coeff_X_pow_mul]
    exact h.2

theorem Prefix.zero (V : Space ℝ) : Prefix V 0 :=
  fun _ => ⟨0,V.zero_mem,fun _ hk => by omega⟩

theorem Prefix.of_starts (h : ∀ i < n, ∃ p ∈ V, Starts p i) : Prefix V n := by
  have h' := Prefix.extend (Prefix.zero V) (le_refl V)
    (b := n) (fun i hi => by rw [zero_add]; exact h i hi)
  rwa [zero_add] at h'

theorem Prefix.of_monomials (h : ∀ i < n, X^i ∈ V) : Prefix V n :=
  of_starts (fun i hi => ⟨_,h i hi,Starts.monomial i⟩)

theorem Prefix.append (h : Prefix V n) (hb : Prefix W b)
    (incl : ∀ q ∈ W, X^n * q ∈ V) : Prefix V (n+b) := by
  apply h.extend le_rfl
  intro i hi
  obtain ⟨p,hp,hz⟩ := hb.starts hi
  exact ⟨_,incl _ hp,hz.shift _⟩

end
end MultiplicationBudget.TaperedConstruction
