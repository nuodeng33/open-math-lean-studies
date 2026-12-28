import ProgramThird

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

lemma solve_smooth (hw : Smooth U w) (hp : ∀ x ∈ U, pivot (w x) ≠ 0)
    {u v z : Ambient → ℝ} (hu : Smooth U u) (hv : Smooth U v) (hz : Smooth U z) :
    Smooth U (fun x => solveD (w x) (u x) (v x) (z x)) := by
  unfold solveD
  apply ContDiffOn.div _ _ hp
  · unfold shiftSq shiftU
    fun_prop
  unfold pivot shiftSq shiftU
  fun_prop

theorem column_read (h : Early U b S) (ht : Wire U b S (fun _ => t)) (hτ : Smooth U τ)
    (hh : Wire U b S (fun x => H t (C (τ x)*X) (w x)))
    (hw : Smooth U w) (hp : ∀ x ∈ U, pivot (w x) ≠ 0)
    {u v z : Ambient → ℝ} (hu : Smooth U u) (hv : Smooth U v) (hz : Smooth U z) :
    ∃ R : Ambient → ℝ[X], Wire U b S R ∧ Wire U b S (fun x =>
      R x * J t (C (τ x)*X) (w x) - rows t (C (τ x)*X) (u x) (v x) (z x)) := by
  let d := fun x => solveD (w x) (u x) (v x) (z x)
  let e := fun x => u x-(shiftU (w x)-w x 0)*d x
  let f := fun x => v x-(shiftSq (w x)-w x 3)*d x
  have hd : Smooth U d := solve_smooth hw hp hu hv hz
  have he : Smooth U e := by unfold e shiftU;unfold Smooth; fun_prop
  have hf : Smooth U f := by unfold f shiftSq;unfold Smooth; fun_prop
  have heu : Smooth U (fun x => shiftU (w x)*e x) := by unfold shiftU;unfold Smooth; fun_prop
  have hfs : Smooth U (fun x => shiftSq (w x)*f x) := by unfold shiftSq;unfold Smooth; fun_prop
  refine ⟨fun x => adjust t (C (τ x)*X) (d x) (e x) (f x),
    ((ht.scale hd).add ((h.input.scale hτ).scale he)).add ((h.power hτ).scale hf),?_⟩
  refine (((hh.scale hd).add ((h.power hτ).scale heu)).add
    ((h.power_four hτ).scale hfs)).congr ?_
  intro x hx
  obtain ⟨h₁,h₂,h₃⟩ := solve_rows (hp x hx) (u x) (v x) (z x)
  have id : ∀ (a b c : ℝ) (U : ℝ[X]) (r : Eleven),
      adjust t U a b c * J t U r -
        rows t U ((shiftU r-r 0)*a+b) ((shiftSq r-r 3)*a+c)
          (-r 6*a+shiftSq r*b+shiftU r*c) =
      C a*H t U r+C (shiftU r*b)*U^2+C (shiftSq r*c)*U^4 := by
    intros
    simp only [adjust,J,rows,H,map_mul,map_sub,map_add,map_neg]
    ring
  have hq := id (d x) (e x) (f x) (C (τ x)*X) (w x)
  unfold e f d at hq
  rw [h₁,h₂,h₃] at hq
  exact hq.symm

lemma table_error {a c d μ : ℝ} {u v : ℝ[X]} (h : Table u v a c d μ) (r : Eleven) :
    C (r 3*shiftSq r)*(C d*u+C μ*H u v r) + C (r 6*shiftU r)*v^4 +
        C (r 6*shiftSq r)*(C c*v^2+C d*v) =
      rows u v (residualX r c μ) (residualY r a μ) (residualZ r a μ) -
        (T u v r-H u v r*J u v r) := by
  rw [raw_residual,h.times_quartic r,h.fifth]
  simp only [rows,residualX,residualY,residualZ,map_mul,map_add,map_sub,map_neg]
  ring

theorem table_read (h : Early U b S) (ht : Wire U b S (fun _ => t)) (hτ : Smooth U τ)
    (hh : Wire U b S (fun x => H t (C (τ x)*X) (w x))) (hw : Smooth U w)
    {a c d μ : Ambient → ℝ} (hc : Smooth U c) (hd : Smooth U d) (hm : Smooth U μ)
    (rule : ∀ x ∈ U, Table t (C (τ x)*X) (a x) (c x) (d x) (μ x)) :
    Wire U b S (fun x =>
      rows t (C (τ x)*X) (residualX (w x) (c x) (μ x))
        (residualY (w x) (a x) (μ x)) (residualZ (w x) (a x) (μ x)) -
        (T t (C (τ x)*X) (w x) - H t (C (τ x)*X) (w x)*J t (C (τ x)*X) (w x))) := by
  have h₁ : Smooth U (fun x => w x 3*shiftSq (w x)) := by unfold shiftSq;unfold Smooth; fun_prop
  have h₂ : Smooth U (fun x => w x 6*shiftU (w x)) := by unfold shiftU;unfold Smooth; fun_prop
  have h₃ : Smooth U (fun x => w x 6*shiftSq (w x)) := by unfold shiftSq;unfold Smooth; fun_prop
  have f := ((ht.scale hd).add (hh.scale hm)).scale h₁
  have g := (h.power_four hτ).scale h₂
  have e := (((h.power hτ).scale hc).add ((h.input.scale hτ).scale hd)).scale h₃
  exact ((f.add g).add e).congr fun x hx => table_error (rule x hx) (w x)

structure PrefixRead (U : Set Ambient) (b : Ambient → ℝ) (S : Ambient → Bank n) (t : ℝ[X]) (τ : Ambient → ℝ)
    (w : Ambient → Eleven) : Prop extends Early U b S where
  quartic : Wire U b S (fun _ => t)
  octic : Wire U b S (fun x => H t (C (τ x)*X) (w x))
  twelve : Wire U b S (fun x => T t (C (τ x)*X) (w x))

lemma PrefixRead.old (h : PrefixRead U b S t τ w) (p : Ambient → ℝ[X]) :
    PrefixRead U b (extend S b p) t τ w :=
  ⟨h.toEarly.old _,h.quartic.old _,h.octic.old _,h.twelve.old _⟩

theorem fourth_gate (hs : Stage U S) (h : Early U b S) (ht : Wire U b S (fun _ => t))
    (hτ : Smooth U τ) (hh : Wire U b S (fun x => H t (C (τ x)*X) (w x)))
    (hw : Smooth U w) (hp : ∀ x ∈ U, pivot (w x) ≠ 0)
    {a c d μ : Ambient → ℝ} (ha : Smooth U a) (hc : Smooth U c)
    (hd : Smooth U d) (hm : Smooth U μ)
    (rule : ∀ x ∈ U, Table t (C (τ x)*X) (a x) (c x) (d x) (μ x)) :
    ∃ R : Ambient → Bank (n+1), Stage U R ∧ PrefixRead U b R t τ w := by
  have hu : Smooth U (fun x => residualX (w x) (c x) (μ x)) := by
    unfold residualX shiftSq
    unfold Smooth; fun_prop
  have hv : Smooth U (fun x => residualY (w x) (a x) (μ x)) := by
    unfold residualY shiftU shiftSq
    unfold Smooth; fun_prop
  have hz : Smooth U (fun x => residualZ (w x) (a x) (μ x)) := by
    unfold residualZ shiftSq
    unfold Smooth; fun_prop
  obtain ⟨R,hR,hcols⟩ := column_read h ht hτ hh hw hp hu hv hz
  have hdr := table_read h ht hτ hh hw hc hd hm rule
  have hj : Wire U b S (fun x => J t (C (τ x)*X) (w x)) :=
    h.shift ht hτ (a := fun x => shiftU (w x)) (c := fun x => shiftSq (w x))
      (by unfold shiftU;unfold Smooth; fun_prop) (by unfold shiftSq;unfold Smooth; fun_prop)
  refine ⟨_,hs.push (hh.add hR) hj,h.old _,ht.old _,hh.old _,?_⟩
  refine (((fresh U _ _ _).sub (hcols.old _)).sub (hdr.old _)).congr ?_
  intro x _
  ring

theorem four_gates (y : Center) (hb : Smooth U b) (hτ : Smooth U τ)
    (hw : Smooth U w) (hp : ∀ x ∈ U, pivot (w x) ≠ 0) :
    ∃ R : Ambient → Bank 6, Stage U R ∧ PrefixRead U b R y.t τ w := by
  obtain ⟨S,hs,he⟩ := starting hb
  obtain ⟨U,hu,ha,hh⟩ := third_gate hs he (he.table y.a y.b y.c) hτ hw
  exact fourth_gate hu ha (ha.table y.a y.b y.c) hτ hh hw hp
    (a := fun x => -y.a*(τ x)^2) (c := fun x => -y.b*(τ x)^3)
    (d := fun x => -y.c*(τ x)^4) (μ := fun x => (τ x)^4)
    (by unfold Smooth; fun_prop) (by unfold Smooth; fun_prop) (by unfold Smooth; fun_prop) (by unfold Smooth; fun_prop)
    (fun x _ => table_rule y.a y.b y.c (τ x))

#print axioms solve_smooth
#print axioms four_gates
end
end MF25.OrdinaryGauge.AnalyticProgram
