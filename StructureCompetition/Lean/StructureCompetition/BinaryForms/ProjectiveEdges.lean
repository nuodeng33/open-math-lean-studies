module

public import StructureCompetition.BinaryForms.EdgeSamples

/-! Disjointness of lifted intervals modulo the projective period follows from the odd disk inverse. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : ℕ → ℂ}
variable {B : ℂ → ℂ} {u v : ℝ × ℝ} {a e s t : ℝ} {φ ψ : ℝ → ℝ}

theorem doubled_angle (s t : ℝ) :
    cis s^2=cis t^2 ↔ ∃ k : ℤ, s=t+k • π := by
  rw [←cis_mul,←cis_mul,cis_eq_iff]
  push_cast
  exact exists_congr (fun k => by rw [zsmul_eq_mul];constructor <;> intro <;> linarith)

theorem square_chart (c s : ℝ) : cis (chart c s)^2=cis s^2 := by
  symm
  exact (doubled_angle _ _).mpr (chart_shift c s)

theorem same_chart {s t : ℝ} (he : cis s^2=cis t^2) (b : ℝ) : chart b s=chart b t := by
  obtain ⟨k,hk⟩ := (doubled_angle _ _).mp he
  rw [hk]
  exact toIocMod_add_zsmul pi_pos _ _ _

theorem ClosedRatio.same_point (h : ClosedRatio d (diskPolynomial d A) B)
    (he : cis s^2=cis t^2) :
    inverseTrace B (cis s)^2=inverseTrace B (cis t)^2 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hv|hv
  · rw [hv]
  rw [hv,h.odd_closed (circle_norm _),neg_sq]

theorem CriticalFrame.lifted_disjoint (h : CriticalFrame d P b S)
    (hb : ClosedRatio d (diskPolynomial d A) B)
    (hu : u∈fullArcs d P b S) (hv : v∈fullArcs d P b S)
    (hφ : LiftedArc d B u.1 u.2 a φ) (hψ : LiftedArc d B v.1 v.2 e ψ)
    (hs : s∈Ioo a (a+step d)) (ht : t∈Ioo e (e+step d))
    (he : cis s^2=cis t^2) :
    u=v ∧ ∃ w∈Ioo u.1 u.2, φ w=s ∧ ψ w=t := by
  obtain ⟨x,hx,rfl⟩ := hφ.onto (h.arc hu).lt hs
  obtain ⟨y,hy,rfl⟩ := hψ.onto (h.arc hv).lt ht
  have hh := hb.same_point he
  rw [hφ.values _ hx,hψ.values _ hy] at hh
  have hi := same_chart hh b
  have gu := (arc_mem.mp hu).1
  have gv := (arc_mem.mp hv).1
  rw [chart_self (show x∈Ioc b (b+π) from
      ⟨(h.bounds _ gu.left).1.trans_lt hx.1,hx.2.le.trans (h.bounds _ gu.right).2⟩),
    chart_self (show y∈Ioc b (b+π) from
      ⟨(h.bounds _ gv.left).1.trans_lt hy.1,hy.2.le.trans (h.bounds _ gv.right).2⟩)] at hi
  subst y
  exact ⟨gu.separate gv hx hy,x,hx,rfl,rfl⟩

end
end StructureCompetition.BinaryForms
