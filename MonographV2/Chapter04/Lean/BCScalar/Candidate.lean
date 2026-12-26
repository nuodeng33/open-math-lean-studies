module

public import BCScalar.Affine
public import PairRows.Main
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! PAIR-CHARTS. Ordinary Euclidean readout spaces, centered and with common affine input changes. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

abbrev Raw := Fin (32+1) → ℝ
abbrev Coefficients := EuclideanSpace ℝ (Fin (32+1))

def encode : Raw ≃L[ℝ] Coefficients := (PiLp.continuousLinearEquiv 2 ℝ _).symm
def coeffs (P : ℝ[X]) := encode (vec 32 P)

def raw (s : Kind) : Set Coefficients :=
  {v | ∃ P, Path s P ∧ Head 32 P ∧ v = coeffs P}

def outputs (s : Kind) : Set Coefficients :=
  {v | ∃ P, Path s P ∧ v = coeffs P}

structure Candidate (s : Kind) where
  G : ℝ[X]
  D : ℝ[X]
  mg : Head s.m G
  md : Head s.n D
  hj : Joint s G D

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

def Candidate.value (x : Candidate s) (u : Auxiliary) :=
  terminal s x.G x.D u

def centeredSet (s : Kind) : Set Coefficients :=
  {v | ∃ x : Candidate s, ∃ u, v = coeffs (x.value u)}

def fullSet (s : Kind) : Set Coefficients :=
  {v | ∃ x : Candidate s, ∃ u a t, a ≠ 0 ∧ v = coeffs (act a t (x.value u))}

theorem raw_subset (s : Kind) : raw s ⊆ centeredSet s := by
  rintro _ ⟨P,hp,hm,rfl⟩
  obtain ⟨G,D,mg,md,h,u,rfl⟩ := (centered_iff s P).mp ⟨hp,hm⟩
  exact ⟨⟨G,D,mg,md,subset_closure ⟨G,D,h,mg.degree.le,md.degree.le,rfl⟩⟩,u,rfl⟩

theorem outputs_subset (s : Kind) : outputs s ⊆ fullSet s := by
  rintro _ ⟨P,hp,rfl⟩
  obtain ⟨G,D,mg,md,h,u,a,t,ha,rfl⟩ := (affine_iff s P).mp hp
  exact ⟨⟨G,D,mg,md,subset_closure ⟨G,D,h,mg.degree.le,md.degree.le,rfl⟩⟩,u,a,t,ha,rfl⟩

end
end MultiplicationBudget.BCScalar
