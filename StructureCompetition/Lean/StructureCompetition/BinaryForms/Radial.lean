module

public import StructureCompetition.BinaryForms.RootLaw

/-! The radial polynomial and rigidity under interpolation at more directions than the degree. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

def radial (n : ℕ) : ℝ[X] := (1+X^2)^n

theorem radial_form (n : ℕ) : Form (2*n) (radial n) := by
  have h : Form 2 ((1:ℝ[X])+X^2) := (show Form 2 1 by simp [Form]).add
    (show Form 2 (X^2) by simp [Form])
  rw [radial,Nat.mul_comm]
  exact h.pow n

theorem radial_trace (n : ℕ) (t : ℝ) : traceForm (2*n) (radial n) t=1 := by
  induction n with
  | zero => simp [traceForm,hom,radial]
  | succ n ih =>
    have h : traceForm 2 (radial 1) t=1 := by
      have he : radial 1=atom 2 1 0 + atom 2 0 1 := by simp [radial,atom,lin]
      rw [he,trace_add,traceForm,traceForm,hom_atom,hom_atom]
      simp
    have he : radial (n+1)=radial n * radial 1 := by simp [radial,pow_succ]
    have h₁ : Form 2 (radial 1) := radial_form 1
    rw [Nat.mul_succ,he,trace_mul (radial_form n) h₁,ih,h,mul_one]

theorem radial_spectral (n : ℕ) : spectral (2*n) (radial n)=1 := by
  obtain ⟨t,_,e⟩ := spectral_contact (2*n) (radial n)
  rw [radial_trace,abs_one] at e
  exact e.symm

theorem radial_ne (n : ℕ) : radial n≠0 := spectral_unit_ne (radial_spectral n)

theorem overdetermined {S : Finset ℝ} (h : ∀ s∈S, s∈period)
    (hd : d<S.card) (hp : Form d P) (hq : Form d Q)
    (he : ∀ s∈S, traceForm d P s=traceForm d Q s) : P=Q := by
  by_contra hn
  obtain ⟨hf,hu⟩ := direction_count (hp.sub hq) (sub_ne_zero.mpr hn)
  have hs : (S : Set ℝ) ⊆ directions d (P-Q) := by
    intro s hs
    exact ⟨h _ hs,by rw [trace_sub,he _ hs,sub_self]⟩
  have hc := (Set.ncard_le_ncard hs hf).trans hu
  rw [Set.ncard_coe_finset] at hc
  exact hd.not_ge hc

theorem constant_even {n : ℕ} (hp : Form (2*n) P) (h : ¬Nonconstant (2*n) P) :
    P=traceForm (2*n) P 0 • radial n := by
  refine trace_ext hp ((radial_form n).scale _) (fun t _ => ?_)
  rw [trace_scale,radial_trace,mul_one]
  exact not_ne_iff.mp (fun ne => h ⟨t,0,ne⟩)

theorem odd_nonconstant (hp : Form d P) (hn : P≠0) (ho : Odd d) : Nonconstant d P := by
  by_contra he
  have hc (t s) : traceForm d P t=traceForm d P s := not_ne_iff.mp (fun ne => he ⟨t,s,ne⟩)
  apply hn
  refine trace_ext hp (show Form d 0 by simp [Form]) (fun t _ => ?_)
  have e := hc (t+π) t
  rw [antipodal,ho.neg_one_pow,neg_one_mul] at e
  rw [show traceForm d P t=0 by linarith only [e]]
  simp [traceForm,hom]

end
end StructureCompetition.BinaryForms
