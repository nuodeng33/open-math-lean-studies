module

public import StructureCompetition.Physical45.FourthResidue

/-! Four products suffice, with continuous weights even where the scale vanishes. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}
variable {τ : D → ℝ} {w : D → Eleven} {t : ℝ[X]}

structure PrefixRead (b : D → ℝ) (S : D → Bank n) (t : ℝ[X]) (τ : D → ℝ)
    (w : D → Eleven) : Prop extends Early b S where
  quartic : Wire b S (fun _ => t)
  octic : Wire b S (fun x => H t (C (τ x)*X) (w x))
  twelve : Wire b S (fun x => T t (C (τ x)*X) (w x))

lemma PrefixRead.old (h : PrefixRead b S t τ w) (p : D → ℝ[X]) :
    PrefixRead b (extend S b p) t τ w :=
  ⟨h.toEarly.old _,h.quartic.old _,h.octic.old _,h.twelve.old _⟩

variable [CompactSpace D]

theorem fourth_gate (hs : Stage S) (h : Early b S) (ht : Wire b S (fun _ => t))
    (hτ : Continuous τ) (hh : Wire b S (fun x => H t (C (τ x)*X) (w x)))
    (hw : Continuous w) (hp : ∀ x, pivot (w x) ≠ 0)
    {a c d μ : D → ℝ} (ha : Continuous a) (hc : Continuous c)
    (hd : Continuous d) (hm : Continuous μ)
    (rule : ∀ x, Table t (C (τ x)*X) (a x) (c x) (d x) (μ x)) :
    ∃ R : D → Bank (n+1), Stage R ∧ PrefixRead b R t τ w := by
  have hu : Continuous (fun x => residualX (w x) (c x) (μ x)) := by
    unfold residualX shiftSq
    fun_prop
  have hv : Continuous (fun x => residualY (w x) (a x) (μ x)) := by
    unfold residualY shiftU shiftSq
    fun_prop
  have hz : Continuous (fun x => residualZ (w x) (a x) (μ x)) := by
    unfold residualZ shiftSq
    fun_prop
  obtain ⟨R,hR,hcols⟩ := column_read h ht hτ hh hw hp hu hv hz
  have hdr := table_read h ht hτ hh hw hc hd hm rule
  have hj : Wire b S (fun x => J t (C (τ x)*X) (w x)) :=
    h.shift ht hτ (a := fun x => shiftU (w x)) (c := fun x => shiftSq (w x))
      (by unfold shiftU;fun_prop) (by unfold shiftSq;fun_prop)
  refine ⟨_,hs.push (hh.add hR) hj,h.old _,ht.old _,hh.old _,?_⟩
  refine (((fresh _ _ _).sub (hcols.old _)).sub (hdr.old _)).congr ?_
  intro x
  ring

theorem four_gates (y : Center) (hb : Continuous b) (hτ : Continuous τ)
    (hw : Continuous w) (hp : ∀ x, pivot (w x) ≠ 0) :
    ∃ R : D → Bank 6, Stage R ∧ PrefixRead b R y.t τ w := by
  obtain ⟨S,hs,he⟩ := starting hb
  obtain ⟨U,hu,ha,hh⟩ := third_gate hs he (he.table y.a y.b y.c) hτ hw
  exact fourth_gate hu ha (ha.table y.a y.b y.c) hτ hh hw hp
    (a := fun x => -y.a*(τ x)^2) (c := fun x => -y.b*(τ x)^3)
    (d := fun x => -y.c*(τ x)^4) (μ := fun x => (τ x)^4)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun x => table_rule y.a y.b y.c (τ x))

end
end StructureCompetition.Physical45.Weights
