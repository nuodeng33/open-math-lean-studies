module

public import TaperedConstruction.Powers
public import TaperedConstruction.Realize

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

variable {ι : Type*} {V W : Bank ι} {r k n b : ℕ}

@[simp] theorem fixed_power (k : ℕ) : (fixed (X^k) : Formal ι) = X^k := by
  simp [fixed]

@[simp] theorem fixed_mul (p q : ℝ[X]) : (fixed (p*q) : Formal ι) = fixed p * fixed q :=
  Polynomial.map_mul _

@[simp] theorem fixed_add (p q : ℝ[X]) : (fixed (p+q) : Formal ι) = fixed p + fixed q :=
  Polynomial.map_add _

@[simp] theorem fixed_smul (c : ℝ) (p : ℝ[X]) :
    (fixed (c • p) : Formal ι) = (MvPolynomial.C c : Weights ι) • (fixed p : Formal ι) := Polynomial.map_smul _ _

theorem Base.initial (h : Base V) (hn : n ≤ r) :
    ∃ W, Build r V n W ∧ ∀ i ≤ n, X^i ∈ W := by
  induction n with
  | zero => exact ⟨V,.stay _,fun i hi => by rw [Nat.eq_zero_of_le_zero hi,pow_zero]; exact h.one⟩
  | succ n ih =>
    obtain ⟨U,hu,hp⟩ := ih (by omega)
    have hw : Build r U 1 (adjoin U (X^n*X)) :=
      .gate (hp n le_rfl) (hu.include h.x) (by rw [←pow_succ,natDegree_X_pow]; exact hn)
    refine ⟨_,hu.then_do hw,fun i hi => ?_⟩
    rcases lt_or_eq_of_le hi with lt|rfl
    · exact hw.include (hp _ (Nat.le_of_lt_succ lt))
    rw [pow_succ]
    exact new_mem _ _

theorem Base.batch (h : Base V) (hr : r ≤ 2^k)
    (f : ℕ → ℕ) (hf : ∀ i < n, f i ≤ r) :
    ∃ W, Build r V (n*(3*k)) W ∧ ∀ i < n, X^(f i) ∈ W :=
  assemble (fun i => X^(f i)) (fun i hi _ le => (h.transport le).power (hf i hi) hr)

structure Tools (V : Bank ι) (n b : ℕ) : Prop where
  first : fixed (X^(e n b)) ∈ V
  second : ∀ c, fixed (D n b c) ∈ V
  both : ∀ c, fixed ((X^(e n b)) * D n b c) ∈ V
  diag : fixed (diagonal n b) ∈ V

def exponents (n b : ℕ) (j : ℕ) :=
  if j=0 then n else if j=1 then n+b else if j=2 then e n b
  else if j=3 then e n b+n else e n b+(n+b)

lemma diagonal_eq (n b : ℕ) : (fixed (diagonal n b) : Formal ι) = X^n * geom X b := by
  rw [diagonal,geom,Finset.mul_sum]
  simp [fixed,Polynomial.map_sum,pow_add]

theorem Base.tools (h : Base V) (hr : r ≤ 2^k) (he : e n b + e n b ≤ r)
    (small : ∀ j < b, X^j ∈ V) :
    ∃ W, Build r V (15*k+1) W ∧ Tools W n b := by
  have hex : ∀ j < 5, exponents n b j ≤ r := by
    intro j hj
    unfold exponents
    unfold e at *
    split_ifs <;> omega
  obtain ⟨U,hu,hp⟩ := h.batch hr _ hex
  have h₀ : X^n ∈ U := hp 0 (by decide)
  have h₁ : X^(n+b) ∈ U := hp 1 (by decide)
  have h₂ : X^(e n b) ∈ U := hp 2 (by decide)
  have h₃ : X^(e n b+n) ∈ U := hp 3 (by decide)
  have h₄ : X^(e n b+(n+b)) ∈ U := hp 4 (by decide)
  have hg : geom X b ∈ U := U.sum_mem (fun j hj => hu.include (small j (Finset.mem_range.mp hj)))
  have hd : (X^n * geom (X : Formal ι) b).natDegree ≤ r := by
    rw [←diagonal_eq]
    apply natDegree_map_le.trans
    exact (diagonal_degree _ _).trans (by unfold e at he; omega)
  have hw : Build r U 1 (adjoin U (X^n * geom X b)) := .gate h₀ hg hd
  refine ⟨_,.merge hu hw (by omega),⟨?_,fun c => ?_,fun c => ?_,?_⟩⟩
  · rw [fixed_power]; exact hw.include h₂
  · rw [D,fixed_add,fixed_smul,fixed_power,fixed_power]
    exact hw.include (U.add_mem h₁ (U.smul_mem _ h₀))
  · rw [D,mul_add,mul_smul_comm,←pow_add,←pow_add,fixed_add,fixed_smul,fixed_power,fixed_power]
    exact hw.include (U.add_mem h₄ (U.smul_mem _ h₃))
  · rw [diagonal_eq]; exact new_mem _ _

end
end MultiplicationBudget.TaperedConstruction
