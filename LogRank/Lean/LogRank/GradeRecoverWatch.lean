module

public import LogRank.GradeProject
public import LogRank.FastInvDeep

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Equiv Finset Matrix Jet Compression Square
open scoped Classical

variable {X Z : Type} [Fintype Z] {d D k j G : ℕ} {w : Z → ℕ}

/-- All measured columns agree with genuine moments inside the original grade cap. -/
def Watched (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ)
    (k : ℕ) (ε : ℝ) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 2*k → ∀ H : Op Z d, Moment.Contractive H →
    (∀ i, H.col i ∈ pos w G z x) →
    en (read H q n) ≤ ε^2*(1 + Angle.mass H)

omit [Fintype Z] in
theorem grade_length (hw : RangeOK w G) (a : Key Z d) :
    wt w a ≤ a.val.length * G := by
  have h (s : List Z) : (s.map w).sum ≤ s.length * G := by
    induction s with
    | nil => simp
    | cons c s ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul,add_comm]
      exact Nat.add_le_add ih (hw c).2
  exact h _

omit [Fintype Z] in
theorem grade_short (hw : RangeOK w G) (a : Key Z j) :
    wt w a ≤ j*G := (grade_length hw a).trans (Nat.mul_le_mul_right G a.property)

omit [Fintype Z] in
theorem broad_truncate (hw : RangeOK w G) (h : j ≤ D)
    {z : X → Z → ℝ} {x : X} {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*(j*G)) z x) :
    central (truncate h v) := by
  obtain ⟨u,hu,he⟩ := hv
  have hc : central u := by
    apply central_of_span
    apply Submodule.span_mono _ hu
    rintro _ ⟨i,rfl⟩
    exact ⟨z i-z x,rfl⟩
  have hh : truncate h v = truncate h u := by
    funext a
    exact he _ ((grade_short hw a).trans (by omega))
  rw [hh]
  exact truncate_central hc _

omit [Fintype Z] in
theorem broad_attenuate {r : Z → ℝ} (hr : ∀ i, 1 ≤ r i) (z : X → Z → ℝ) (x : X)
    {v : Key Z D → ℝ} (hv : v ∈ broad w G (inflate r z) x) :
    attenuate r v ∈ broad w G z x := by
  obtain ⟨u,hu,he⟩ := hv
  exact ⟨attenuate r u,attenuate_space hr z x hu,fun a ha => by rw [attenuate,attenuate,he a ha]⟩

theorem broad_probe (h : j ≤ d) (hj : 1 ≤ j) (w : Z → ℕ) (G : ℕ)
    (z : X → Z → ℝ) (x : X) (H : Op Z j) (i : Key Z d) :
    (expandProbe h (F₀ w (j*G) z x) H).col i ∈ pos w G z x := by
  have hm : G ≤ j*G := by simpa only [one_mul] using Nat.mul_le_mul_right G hj
  apply pos_mono w (j*G) z x hm
  unfold expandProbe
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  exact F₀_mem w _ z x _

end LogRank.Grade
