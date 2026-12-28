module

public import MatrixCertificates.MultiplicationScaling

/-! Shared five-product outputs in MEAN-PAIR and PAIR-CHARTS, with output caps applied before closure. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

def addRow (V : Space ℝ) (p : ℝ[X]) : Space ℝ := V ⊔ Submodule.span ℝ {p}

inductive Grow : ℕ → Space ℝ → Prop where
  | start : Grow 0 (inputs ℝ)
  | step {n : ℕ} {V : Space ℝ} {f g : ℝ[X]} (h : Grow n V)
      (hf : f ∈ V) (hg : g ∈ V) : Grow (n+1) (addRow V (f*g))

def Pair (M D : ℝ[X]) := ∃ V, Grow 5 V ∧ M ∈ V ∧ D ∈ V

def Pair12 (P D : ℝ[X]) := ∃ V, Grow 4 V ∧ ∃ f ∈ V, ∃ g ∈ V,
  f.natDegree = 12 ∧ g.natDegree = 12 ∧ P ∈ addRow V (f*g) ∧ D ∈ addRow V (f*g)

def vec (m : ℕ) (p : ℝ[X]) : Fin (m+1) → ℝ := fun i => p.coeff i.val

def joint (m n : ℕ) (P : ℝ[X] → ℝ[X] → Prop) :
    Set ((Fin (m+1) → ℝ) × (Fin (n+1) → ℝ)) :=
  {z | ∃ f g : ℝ[X], P f g ∧ f.natDegree ≤ m ∧ g.natDegree ≤ n ∧ z = (vec m f,vec n g)}

def E : Space ℝ := addRow (addRow (inputs ℝ) (X^2)) (X^4)

def quart (d e : ℝ) := X^4+C d*X^2+C e*X

def residue (H : ℝ[X]) (d e : ℝ) :=
  H.coeff 3 - d*H.coeff 5 - e*H.coeff 6 + 2*d*e

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma oldRow (h : p ∈ V) : p ∈ addRow V q := Submodule.mem_sup_left h

lemma newRow (V : Space ℝ) (q : ℝ[X]) : q ∈ addRow V q :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self q)

lemma splitRow (hp : p ∈ addRow V q) : ∃ v ∈ V, ∃ c : ℝ, p = v+c • q := by
  obtain ⟨v,hv,u,hu,h⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨v,hv,a,h.symm⟩

theorem Grow.prepend (run : Grow n V) (finish : Computes V m p) :
    Computes (inputs ℝ) (n+m) p := by
  induction run generalizing m with
  | start => simpa only [zero_add]
  | step h hf hg ih =>
    rw [Nat.add_right_comm,add_assoc]
    exact ih (.gate hf hg finish)

theorem Grow.computes (run : Grow n V) (hp : p ∈ V) :
    Computes (inputs ℝ) n p := run.prepend (.finish hp)

theorem Pair12.pair (h : Pair12 P D) : Pair P D := by
  obtain ⟨V,run,f,hf,g,hg,_,_,hP,hD⟩ := h
  exact ⟨_,run.step hf hg,hP,hD⟩

end
end MultiplicationBudget.ABCCommon
