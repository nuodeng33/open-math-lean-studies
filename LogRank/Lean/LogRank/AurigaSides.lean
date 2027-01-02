module

public import LogRank.AurigaMask
public import LogRank.AurigaDuo
public import LogRank.ArcBandOrthogonal

/-! Split the output mask into two summands. Each diagonal frame is zero off its own side. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Auriga

open Real Finset Matrix Jet Compression Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J L H D Z : Type} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
    [Fintype D] [Fintype Z]
    {d h n N : ℕ} {a t κ τ U V W : ℝ}

def side : I ⊕ J → Prop := Sum.elim (fun _ => True) (fun _ => False)

variable {p ρ k : I → ℝ} {q τ' k' : J → ℝ}

omit [Fintype I] [Fintype J] in
theorem control_left (h : Control (fun _ => True) p ρ k) :
    Control side (Sum.elim p (fun _ : J => 0)) (Sum.elim ρ τ') (Sum.elim k k') := by
  intro a ha ha'
  obtain ⟨B,C,hb,hc,he,hi,ho⟩ := h a ha ha'
  refine ⟨B,C,hb,hc,he,?_,?_⟩
  · rintro (i|i) hu
    · exact hi i hu
    simpa using hb
  rintro (i|i) hu
  · exact ho i trivial
  exact False.elim hu

omit [Fintype I] [Fintype J] in
theorem control_right (h : Control (fun _ => True) q τ' k') :
    Control (fun o => ¬side o) (Sum.elim (fun _ : I => 0) q)
      (Sum.elim ρ τ') (Sum.elim k k') := by
  intro a ha ha'
  obtain ⟨B,C,hb,hc,he,hi,ho⟩ := h a ha ha'
  refine ⟨B,C,hb,hc,he,?_,?_⟩
  · rintro (i|i) hu
    · simpa using hb
    exact hi i hu
  rintro (i|i) hu
  · exact False.elim (hu trivial)
  exact ho i trivial

variable {s : I → Prop} {p' : I → ℝ} {A : Matrix I (I × J) ℝ} {y : ℝ}

omit [Fintype I] [Fintype J] in
theorem turn_sum (s : I → Prop) (S F : Finset I) (A : Matrix I (I × J) ℝ) :
    Exchange.turn (Thermo.mask S F A) =
     Exchange.turn (Thermo.mask (S.filter s) F A) +
     Exchange.turn (Thermo.mask (S.filter (fun i => ¬s i)) F A) := by
  ext i ⟨j,o⟩
  by_cases h : s o <;> simp [Exchange.turn,Thermo.mask,h]

theorem both [DecidableEq I] (h : ChainBound (diagonal p) A y)
    (h' : ChainBound (diagonal p') A y)
    (hp : Control s p ρ k) (hp' : Control (fun i => ¬s i) p' ρ k) :
    Thermo.Turns A ρ k ((2^12*y)^2) := by
  intro a ha ha' S F hs hf
  have h₀ := half h hp ha ha' (S.filter s) F (fun _ hi => (mem_filter.mp hi).2)
    (fun i hi => hs i (mem_filter.mp hi).1) hf
  have h₁ := half h' hp' ha ha' (S.filter (fun i => ¬s i)) F
    (fun _ hi => (mem_filter.mp hi).2) (fun i hi => hs i (mem_filter.mp hi).1) hf
  have hy := h.nn
  rw [turn_sum s]
  apply (Arc.cost_add_sq (by positivity) (by positivity) h₀ h₁).weaken
  calc
    _ = (2^9*y*a)^2 := by ring
    _ ≤ (2^12*y*a)^2 := by gcongr <;> norm_num
    _ = _ := by ring

end LogRank.Auriga
