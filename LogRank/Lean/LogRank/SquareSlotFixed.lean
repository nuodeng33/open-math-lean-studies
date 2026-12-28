module

public import LogRank.SquareSlotMoments
public import LogRank.JetPositive

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k : ℕ} {v : Key Z D → ℝ} {f q : Key Z d → ℝ}

omit [Fintype Z] in
theorem clean_eq_erase (u : Key Z d → ℝ) : clean u = Jet.erase u := by
  funext i
  by_cases hi : i = empty Z d
  · rw [hi,clean_nil,erase_empty]
  simp [clean,present,Jet.erase,Jet.one,hi]

theorem clean_fixed (z : X → Z → ℝ) (x i : X) :
    F (d := d) z x *ᵥ clean (Jet.eval (z i-z x)) = clean (Jet.eval (z i-z x)) := by
  rw [clean_eq_erase]
  have hp := (mem_positive z x).mp (positive_eval (d := d) z x i)
  exact F_fix z x hp.1 hp.2

theorem F_orth (z : X → Z → ℝ) (x : X) :
    Moment.Contractive (1-F (d := d) z x) := by
  intro u
  rw [Moment.test,sub_mulVec,one_mulVec]
  exact proj_residual (F_symm _ _) (F_idem _ _) u

theorem F_identity {z : X → Z → ℝ} {x : X} {H : Op Z d} (h : F z x * H = H)
    (i : Key Z d) : H.col i ∈ positive z x := by
  rw [← h,← F_range z x]
  exact ⟨H.col i,rfl⟩

/-- All measurements on the right side use actual positive moment columns.
The price of a measurement depends on its squared Hilbert-Schmidt norm. -/
def Monitored (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ k → ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z x) →
    en (read H q (s+s)) ≤ ε^2*(1 + Angle.mass H)

theorem inversion_actual (h : d ≤ D) (hd : d+d ≤ D) (z : X → Z → ℝ) (x : X)
    (hv : v ∈ space z x) (hv' : en v ≤ 1)
    (hd' : 1 ≤ d) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hkd : 2*k ≤ d) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (ht : (D+1) * en (above d v) ≤ ε^2) (hq : en (q-concat f f) ≤ ε^2)
    (hw : Monitored z x q k ε) :
    |f ⬝ᵥ truncate h v|^4 ≤ 2^(10*d^3+30*d^2+10*d+27) * ε :=
  inversion_moments h hd (fun i => z i-z x) hv hv' (clean_fixed z x)
    (F_orth _ _) (F_contractive _ _) (F_idem _ _) hd' hf hz hk hkd he he'
    ht hq (fun s hs hsk H hH hi => hw s hs hsk H hH (F_identity hi))

end LogRank.Square
