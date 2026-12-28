import ProgramLines

namespace MF25.OrdinaryGauge.AnalyticProgram
open StructureCompetition Physical45 Physical45.Weights Marks45 Polynomial
open Set Filter Topology
open scoped Polynomial ContDiff
noncomputable section
set_option maxRecDepth 5600
set_option maxHeartbeats 1250000

variable {U : Set Ambient} {n : ℕ} {S : Ambient → Bank n}
  {b : Ambient → ℝ} {p q : Ambient → ℝ[X]}
variable {τ : Ambient → ℝ} {w : Ambient → Eleven} {t : ℝ[X]}
variable {d : Ambient → Thirteen} {z : Ambient → Marks45.Chart} {v : Ambient → ℝ}

structure Early (U : Set Ambient) (b : Ambient → ℝ) (S : Ambient → Bank n) : Prop where
  unit : Wire U b S (fun _ => 1)
  input : Wire U b S (fun _ => X)
  second : Wire U b S (fun _ => X^2)
  fourth : Wire U b S (fun _ => X^4)

lemma Early.old (h : Early U b S) (p : Ambient → ℝ[X]) : Early U b (extend S b p) :=
  ⟨h.unit.old _,h.input.old _,h.second.old _,h.fourth.old _⟩

lemma Early.scalar (h : Early U b S) {f : Ambient → ℝ} (hf : Smooth U f) :
    Wire U b S (fun x => C (f x)) :=
  (h.unit.scale hf).congr fun _ _ => mul_one _

lemma Early.table (h : Early U b S) (a c d : ℝ) : Wire U b S (fun _ => quartic a c d) :=
  ((h.fourth.add (h.second.scale (contDiffOn_const (c := a)))).add
    (h.input.scale (contDiffOn_const (c := c)))).add (h.scalar (contDiffOn_const (c := d)))

lemma Early.power (h : Early U b S) {τ : Ambient → ℝ} (ht : Smooth U τ) :
    Wire U b S (fun x => (C (τ x)*X)^2) :=
  (h.second.scale (ht.pow 2)).congr fun _ _ => by rw [map_pow,mul_pow]

lemma Early.power_four (h : Early U b S) {τ : Ambient → ℝ} (ht : Smooth U τ) :
    Wire U b S (fun x => (C (τ x)*X)^4) :=
  (h.fourth.scale (ht.pow 4)).congr fun _ _ => by rw [map_pow,mul_pow]

theorem starting (hb : Smooth U b) :
    ∃ T : Ambient → Bank 4, Stage U T ∧ Early U b T := by
  let R : Ambient → Bank 2 := fun _ => ![1,X]
  have hu : Wire U b R (fun _ => 1) := by
    refine ⟨fun _ => ![1,0],contDiffOn_const,fun x _ => ?_⟩
    simp [line,R,Fin.sum_univ_two,taylor_one]
  have hx : Wire U b R (fun _ => X) := by
    refine ⟨fun x => ![b x,1],contDiffOn_pi.mpr fun i => ?_,fun x _ => ?_⟩
    · fin_cases i
      · exact hb
      exact contDiffOn_const
    simp [line,R,Fin.sum_univ_two,taylor_X,add_comm]
  have hs : Stage U R := Stage.start
  let T := extend R b (fun _ => X*X)
  have h₂ : Wire U b T (fun _ => X^2) :=
    (fresh U R b (fun _ => X*X)).congr fun _ _ => (pow_two X).symm
  refine ⟨_,(hs.push hx hx).push h₂ h₂,((hu.old _).old _),((hx.old _).old _),h₂.old _,?_⟩
  exact (fresh U T b (fun _ => X^2*X^2)).congr fun _ _ => (pow_add X 2 2).symm

lemma Early.shift (h : Early U b S) (ht : Wire U b S (fun _ => t))
    (hu : Smooth U τ) {a c : Ambient → ℝ} (ha : Smooth U a) (hc : Smooth U c) :
    Wire U b S (fun x => t+C (a x)*(C (τ x)*X)+C (c x)*(C (τ x)*X)^2) :=
  (ht.add ((h.input.scale hu).scale ha)).add ((h.power hu).scale hc)

theorem third_gate (hs : Stage U S) (h : Early U b S)
    (ht : Wire U b S (fun _ => t)) (hu : Smooth U τ) (hw : Smooth U w) :
    ∃ R : Ambient → Bank (n+1), Stage U R ∧ Early U b R ∧
      Wire U b R (fun x => H t (C (τ x)*X) (w x)) := by
  have hw' (i : Fin 11) : Smooth U (fun x => w x i) :=
    (contDiffOn_pi.mp hw) i
  have hc : Smooth U (fun x => beta (w x)) := by
    unfold beta
    exact ((hw' 3).sub contDiffOn_const).div_const _
  have ha : Smooth U (fun x => alpha (w x)) := (hw' 6).sub ((hw' 0).mul hc)
  have hf := h.shift ht hu ha hc
  have hg := h.shift ht hu ((hw' 0).sub ha) ((hw' 3).sub hc)
  have h₁ := (h.power hu).scale (ha.mul ((hw' 0).sub ha))
  have h₂ := (h.power_four hu).scale (hc.mul ((hw' 3).sub hc))
  refine ⟨_,hs.push hf hg,h.old _,((fresh U _ _ _).sub ((h₁.add h₂).old _)).congr ?_⟩
  intro x _
  rw [sub_eq_add_neg,add_comm]
  exact (sub_eq_iff_eq_add.mp (third_identity t (C (τ x)*X) (w x))).symm

#print axioms starting
#print axioms third_gate
end
end MF25.OrdinaryGauge.AnalyticProgram
