module

public import LogRank.FlintPrefix
public import LogRank.FlintSpan

/-! Enlarge one prefix by every direction requested in a later prefix, paying the rank of the residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flint

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I : Type} [Fintype Z] [Fintype I] {d h K s : ℕ}
    {u g : Key Z h → ℝ} {F P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {R ρ ε δ α μ η : ℝ}

variable {N i j : ℕ}

def extra (u : Key Z h → ℝ) (V : Matrix (Key Z h) I ℝ) (N i : ℕ) :=
  (V - Arc.G u N i * V).rank

omit [Fintype I] in
theorem extend (hi : i ≤ j) (hv : Arc.G u N j * V = V) :
    ∃ A : Op Z h, PairBand.Ortho A ∧ A * Arc.G u N i = Arc.G u N i ∧ A * V = V ∧
      Arc.G u N j * A = A ∧
      Angle.mass (A - Arc.G u N i * A) = (extra u V N i : ℝ) ∧
      Angle.mass A = Angle.mass (Arc.G u N i) + extra u V N i := by
  let E := Arc.G u N i
  have hE := Arc.G_ortho u N i
  obtain ⟨C,hC,h₁,h₂,h₃,h₄,hm⟩ := supplement hE (Arc.G_nested u N hi) hv
  have hA : PairBand.Ortho (Arc.G u N i + C) := by
    refine ⟨by rw [transpose_add,hE.symm,hC.symm],?_⟩
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,hE.sq,h₁,h₂,hC.sq,add_zero,zero_add]
  refine ⟨E+C,hA,?_,?_,?_,?_,?_⟩ <;> unfold E
  · rw [Matrix.add_mul,hE.sq,h₂,add_zero]
  · rw [Matrix.add_mul,h₄,add_sub_cancel]
  · rw [Matrix.mul_add,Arc.G_nested _ _ hi,h₃]
  · rw [Matrix.mul_add,hE.sq,h₁,add_zero,add_sub_cancel_left]
    exact hm
  · rw [show (extra u V N i:ℝ) = Angle.mass C from hm.symm]
    rw [Angle.mass,Angle.mass,Angle.mass,hA.symm,hA.sq,hE.symm,hE.sq,hC.symm,hC.sq,
      Matrix.trace_add]

def Spread (K d : ℕ) (ρ ε δ α : ℝ) (g u : Key Z h → ℝ) : Prop :=
  ∀ (I : Type) (V : Matrix (Key Z h) I ℝ) (N i j : ℕ), i ≤ j → j ≤ N →
    Arc.G u N j * V = V →
    ∃ A : Op Z h, PairBand.Ortho A ∧ A * Arc.G u N i = Arc.G u N i ∧ A * V = V ∧
      Arc.G u N j * A = A ∧
      Angle.mass A = Angle.mass (Arc.G u N i) + extra u V N i ∧
      ∀ s, 1 ≤ s → s ≤ h →
        α^(2*s) * en (read (down Z h * A) (concat g g) s) ≤
          prefixPrice K d h s i j ρ ε δ (extra u V N i) (Angle.mass A)

theorem spread (ht : Jade.Target P ε u) (hs : ∀ s, 1 ≤ s → s ≤ h →
    Fold.Screen K d s ρ ε δ α g u P) : Spread K d ρ ε δ α g u := by
  intro J B M l m hi hj hv
  obtain ⟨A,ha,he,hv',hg,hr,hm⟩ := extend hi hv
  exact ⟨A,ha,he,hv',hg,hm,fun _ h₁ h₂ => select ht (hs _ h₁ h₂)
    (hi.trans hj) hj ha.short hg hr.le le_rfl⟩

end LogRank.Flint
