module

public import TaperedConstruction.Gates

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

abbrev Request (ι : Type*) := ℕ → ι → ℝ[X]

namespace Widths

variable {ι : Type*}

def Allowed (p : Widths) (s : ℕ) (d : Request ι) : Prop :=
  ∀ i < p.w 0, ∀ j, d i j ∈ (p.dataAt (p.stop s i)).Z i

def Prepared (p : Widths) (s : ℕ) (V : Bank ι) : Prop :=
  ∀ t ≤ s, (p.dataAt t).V ≤ available V (p.cap t)

def Carries (p : Widths) (s : ℕ) (V : Bank ι) (F : ℕ → Formal ι) (d : Request ι) : Prop :=
  ∀ i < p.w 0, let t := p.stop s i
    Usable V (p.cap t) (F i) ∧ origin (F i) = (p.dataAt t).Y i ∧
      ∀ j, variation j (F i) = d i j

def reserved (p : Widths) (s : ℕ) :=
  (p.dataAt (s+1)).V ⊔ Submodule.span ℝ {diagonal (p.N s) (p.w (s+1))}

structure Split (p : Widths) (s : ℕ) (d old f g : Request ι) : Prop where
  prev : p.Allowed s old
  frozen : ∀ i, p.w (s+1) ≤ i → old i = d i
  active : ∀ i < p.w (s+1), ∀ j, f i j ∈ p.reserved s ∧ g i j ∈ (p.dataAt s).V ∧
    d i j = X ^ (p.step s) * old i j + p.factor s i * g i j + f i j

variable {p : Widths} {s : ℕ} {d : Request ι}

theorem Allowed.split (h : p.Allowed (s+1) d) :
    ∃ old f g, p.Split s d old f g := by
  have choice (i : ℕ) (j : ι) : ∃ z f g : ℝ[X],
      (i < p.w 0 → z ∈ (p.dataAt (p.stop s i)).Z i) ∧
      (p.w (s+1) ≤ i → z = d i j) ∧
      (i < p.w (s+1) → f ∈ p.reserved s ∧ g ∈ (p.dataAt s).V ∧
        d i j = X ^ p.step s * z + p.factor s i * g + f) := by
    by_cases hi : i < p.w (s+1)
    · have hh := h i (hi.trans_le (p.w_le _)) j
      rw [p.stop_active hi,dataAt] at hh
      obtain ⟨f,hf,g,hg,z,hz,he⟩ := side_parts hh
      refine ⟨z,f,g,?_,fun hlo => (hi.not_ge hlo).elim,fun _ => ⟨?_,hg,he⟩⟩
      · intro _
        rw [p.stop_active (hi.trans_le (p.taper (Nat.le_succ s)))]
        exact hz
      · rw [reserved,dataAt]
        exact hf
    · refine ⟨d i j,0,0,?_,fun _ => rfl,fun hl => (hi hl).elim⟩
      intro h₀
      have hh := h i h₀ j
      rwa [stop,ite_eq_right hi] at hh
  choose old f g h₁ h₂ h₃ using choice
  exact ⟨old,f,g,fun i hi j => h₁ i j hi, fun i hi => funext fun j => h₂ i j hi,
    fun i hi j => h₃ i j hi⟩

end Widths
end
end MultiplicationBudget.TaperedConstruction
