import ProgramRestore
import ProgramLayout

/-! Realization of the reciprocal chart for general regular solutions.
All seven pairs of factor lines and the final readout are analytic on one
open subset of the full 45-dimensional space, with no sign fixed in advance. -/
namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000


open IsolatedGaps

variable {U : Set Ambient} {τ : ℝ} {z : Ambient → Marks45.Chart} {y : Center}

def upper (y : Center) (τ : ℝ) (z : Ambient → Marks45.Chart) (Q : Ambient) :=
  taylor (-translation Q) (F y.t (C τ*X) (z Q))

def lower (y : Center) (τ : ℝ) (z : Ambient → Marks45.Chart) (Q : Ambient) :=
  taylor (-translation Q) (G y.t (C τ*X) (z Q))

theorem select_lines (ho : IsOpen U) (ht : τ ≠ 0)
    (hp : ∀ Q ∈ U, Q 44 ≠ 0) (hz : ∀ Q ∈ U, AnalyticAt ℝ z Q)
    (hf : ∀ Q ∈ U, Fitted y τ Q (z Q)) :
    Layout U make (upper y τ z) (lower y τ z) := by
  let b := fun Q => -translation Q
  let H := fun Q => F y.t (C τ*X) (z Q) * G y.t (C τ*X) (z Q)
  have hb : Smooth U b := fun Q hQ =>
    (translate_regular (hp Q hQ)).neg.contDiffAt.contDiffWithinAt
  have hlead : Smooth U (fun Q => Q 44) := fun Q _ =>
    (coord_at Q 44).contDiffAt.contDiffWithinAt
  have hs : Smooth U z := fun Q hQ => (hz Q hQ).contDiffAt.contDiffWithinAt
  obtain ⟨R,hR,h⟩ := six_gates y hb (contDiffOn_const (c := τ)) hs
    (fun Q hQ => (hf Q hQ).1)
  refine ⟨R,hR.fixed ho,h.hi.analytic ho,h.lo.analytic ho,?_⟩
  have he := h.toEarly.correct ht hp hs hf
  obtain ⟨w,hw,ew⟩ :=
    (((fresh U R b H).add (h.extra.old H)).add (he.old H)).scale hlead
  refine ⟨w,controls_of_smooth ho hw,fun Q hQ => ?_⟩
  have eq := ew Q hQ
  have e : extend R b H Q = Fin.cons (upper y τ z Q * lower y τ z Q) (R Q) := by
    unfold extend H upper lower b
    rw [taylor_mul]
  rw [e] at eq
  refine eq.trans ?_
  change taylor (-translation Q) (C (Q 44) * (output y.t (C τ*X) (z Q) +
    (reduced Q - output y.t (C τ*X) (z Q)))) = make Q
  rw [add_sub_cancel,undo_reduced Q (hp Q hQ)]

structure Selection (y : Center) (τ : ℝ) (P : Ambient) (x : Marks45.Chart)
    (U : Set Ambient) (z : Ambient → Marks45.Chart) : Prop where
  opened : IsOpen U
  inside : P ∈ U
  branch : Transition45.Branch (system y τ) 0 P x z
  analytic : ∀ Q ∈ U, AnalyticAt ℝ z Q
  full : ∀ Q ∈ U, Q 44 ≠ 0
  solves : ∀ Q ∈ U, Fitted y τ Q (z Q)
  regular : ∀ Q ∈ U, Regular (model (y.tableAt τ)) (z Q)
  lines : Layout U make (upper y τ z) (lower y τ z)

theorem regular_analytic_program (ht : τ ≠ 0) {P : Ambient} (hp : P 44 ≠ 0)
    {x : Marks45.Chart} (h : Fitted y τ P x) (hr : Regular (model (y.tableAt τ)) x) :
    ∃ U z, Selection y τ P x U z := by
  obtain ⟨U,ho,hP,s,br,hs⟩ := regular_branch ht hp h hr
  have ha := fun Q hQ => (hs Q hQ).1
  have hl := fun Q hQ => (hs Q hQ).2.1
  have hf := fun Q hQ => (hs Q hQ).2.2.1
  exact ⟨U,s,ho,hP,br,ha,hl,hf,fun Q hQ => (hs Q hQ).2.2.2,select_lines ho ht hl ha hf⟩

/-- Every selected branch simultaneously supplies a seven-product program
in the original predicate and a compact-local bound on all raw weights. -/
theorem Selection.realizes {P : Ambient} {x : Marks45.Chart}
    (H : Selection y τ P x U z) (ht : τ ≠ 0) :
    (∀ Q ∈ U, (make Q).natDegree = 44 ∧
      ∃ R, PencilSelection.Program PencilSelection.initial 7 R ∧ make Q ∈ R) ∧
    (∀ K : Set Ambient, IsCompact K → K ⊆ U →
      ∃ B : ℝ, ∀ Q ∈ K, Seven B (make Q) (upper y τ z Q) (lower y τ z Q)) :=
  ⟨fun Q hQ => ordinary_program ht (H.full Q hQ) (H.solves Q hQ),
   fun _ hc hs => H.lines.bound hc hs⟩

theorem monic_centered_program (y : Center) (ht : τ ≠ 0)
    {p : ℝ[X]} (hd : p.natDegree ≤ 44) (hh : p.coeff 44 = 1) (hl : p.coeff 43 = 0)
    {x : Marks45.Chart} (hs : Strict x)
    (he : model (y.tableAt τ) x = active y.a y.b y.c τ p)
    (hr : Regular (model (y.tableAt τ)) x) :
    ∃ U z, Selection y τ (coordinates 45 p) x U z := by
  have hp : coordinates 45 p 44 = 1 := hh
  have hz : coordinates 45 p 43 = 0 := hl
  have eq : reduced (coordinates 45 p) = p := by
    rw [reduced,translation,hp,hz,make_inv (Nat.lt_succ_of_le hd)]
    simp
  exact regular_analytic_program ht (show coordinates 45 p 44 ≠ 0 by rw [hp];exact one_ne_zero) ⟨hs,by rw [eq,he]⟩ hr

#print axioms select_lines
#print axioms regular_analytic_program
#print axioms Selection.realizes
#print axioms monic_centered_program
end
end MF25.OrdinaryGauge.AnalyticProgram
