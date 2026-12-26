module

public import TaperedConstruction.Produce

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

namespace Widths
variable (p : Widths)

/-- Two shared reference values suffice for the base of an entire layer. -/
def ref (u : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | t+1 => X ^ (p.step t) * ref u t + D (p.N t) (p.w (t+1)) (p.τ t * u)

def intercept (s : ℕ) := p.ref 0 s
def increment (s : ℕ) := p.ref 1 s - p.ref 0 s

theorem ref_affine (u : ℝ) (s : ℕ) :
    p.ref u s = p.ref 0 s + u • (p.ref 1 s - p.ref 0 s) := by
  induction s with
  | zero => simp [ref]
  | succ s ih =>
    rw [ref,ih,ref,ref]
    simp only [D,smul_eq_C_mul,map_mul,map_zero,map_one]
    ring

theorem base_value (s i : ℕ) :
    (p.dataAt s).Y i = X^i * (p.intercept s + ((2:ℝ)^i) • p.increment s) := by
  rw [intercept,increment,←ref_affine]
  induction s with
  | zero => simp [dataAt,ref]
  | succ s ih =>
    change sourceValue (p.N s) (p.w (s+1)) (p.τ s) (p.dataAt s).Y i = _
    rw [sourceValue,ih,ref,mark,step]
    ring

theorem ref_degree (u : ℝ) (s : ℕ) : (p.ref u s).natDegree ≤ p.cap s := by
  induction s with
  | zero => simp [ref]
  | succ s ih =>
    rw [ref]
    refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · rw [cap_double]
      apply (natDegree_mul_le ..).trans
      rw [natDegree_X_pow]
      exact Nat.add_le_add (p.step_cap _) ih
    · exact (D_degree ..).trans ((p.step_lower s).trans
        ((p.step_cap s).trans (p.cap_mono (Nat.le_succ _))))

variable {p} {ι : Type*} {V W : Bank ι} {r s : ℕ}

theorem Ready.ref_build (h : p.Ready s V) (hr : p.cap s ≤ r) (u : ℝ) :
    ∃ W, Build r V s W ∧ fixed (p.ref u s) ∈ W := by
  induction s with
  | zero => exact ⟨V,.stay _,by simp [ref,fixed]⟩
  | succ s ih =>
    obtain ⟨W,hw,hm⟩ := ih h.prev ((p.cap_mono (Nat.le_succ _)).trans hr)
    have hf := hw.include (h.first s (Nat.lt_succ_self _))
    have hd : ((fixed (X^p.step s) : Formal ι)*fixed (p.ref u s)).natDegree ≤ r := by
      rw [←fixed_mul]
      apply natDegree_map_le.trans
      rw [cap_double] at hr
      apply (natDegree_mul_le ..).trans
      rw [natDegree_X_pow]
      exact (Nat.add_le_add (p.step_cap s) (p.ref_degree u s)).trans hr
    have hz := Build.gate hf hm hd
    refine ⟨_,hw.then_do hz,?_⟩
    rw [ref,fixed_add,fixed_mul]
    exact Submodule.add_mem _ (new_mem _ _) (hz.include
      (hw.include (h.second s (Nat.lt_succ_self _) _)))

theorem Ready.references (h : p.Ready s V) (hr : p.cap s ≤ r) :
    ∃ W, Build r V (2*s) W ∧ Usable W (p.cap s) (fixed (p.intercept s)) ∧
      Usable W (p.cap s) (fixed (p.increment s)) := by
  obtain ⟨U,hu,h₀⟩ := h.ref_build hr 0
  obtain ⟨W,hw,h₁⟩ := (h.transport hu.include).ref_build hr 1
  have a : Usable W (p.cap s) (fixed (p.ref 0 s)) :=
    ⟨hw.include h₀,natDegree_map_le.trans (p.ref_degree _ _)⟩
  have b : Usable W (p.cap s) (fixed (p.ref 1 s)) :=
    ⟨h₁,natDegree_map_le.trans (p.ref_degree _ _)⟩
  refine ⟨W,.merge hu hw (by omega),a,?_⟩
  rw [increment,fixed,Polynomial.map_sub]
  exact b.sub a

end Widths
end
end MultiplicationBudget.TaperedConstruction
