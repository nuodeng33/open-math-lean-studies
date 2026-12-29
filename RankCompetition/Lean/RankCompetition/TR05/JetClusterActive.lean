module

public import RankCompetition.TR05.JetClusterAxes
public import RankCompetition.TR05.JetClusterPrimary
public import RankCompetition.TR05.JetClusterSecondary

/-!
Realize the interactions on disjoint strips in the receiving row.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Plan
variable [Fintype T] {D : Plan I T} (h : D.Ready a b r)
include h

theorem Ready.arrivals (i : I) :
    ∃ x : ↥(D.first i) → Seed (Fin a) (Fin b), ∀ z : T → Seed (Fin a) (Fin b),
      (∀ t : ↥(D.first i), z t.val = x t) →
      Stock (D.least i z) (D.prior i+D.forward i)
        (fun x y => x.val < a-D.size i ∧ D.tailSlot b i ≤ y.val ∧ y.val < b-D.size i) := by
  have he : (∑ t : ↥(D.first i), D.n t.val) = D.prior i := by
    unfold prior
    simpa only [attach_eq_univ] using sum_attach (D.first i) D.n
  have hc := h.room i
  have hl : D.tailSlot b i + D.prior i = b-D.size i := by unfold tailSlot;omega
  obtain ⟨x,hx⟩ := primary (fun t : ↥(D.first i) => D.n t.val) (fun _ => h.pos _)
    (Nat.sub_le a (D.size i)) (by rw [he];omega : D.tailSlot b i + (∑ t : ↥(D.first i), D.n t.val) ≤ b)
    (fun t => by rw [he]; exact h.cross _ _ t.property)
  refine ⟨x,fun z hz => ?_⟩
  have hv := D.use_all i z
  have hh := hx (D.least i z) (fun t p hp => by rw [← hz];exact hv.line _ _ hp)
    (fun s t hn p hp q hq => by
      rw [← hz,← hz]
      exact hv.main _ _ ((D.first_iff _ _).mp s.property) ((D.first_iff _ _).mp t.property)
        (fun ex => hn (Subtype.ext ex)) _ hp _ hq)
  simp only [he,hl,add_mul,one_mul,sum_add_distrib] at hh
  have hw : (∑ t : ↥(D.first i), (D.prior i-D.n t.val)*D.n t.val) = D.forward i := by
    unfold forward
    simpa only [attach_eq_univ] using sum_attach (D.first i)
      (fun t => (D.prior i-D.n t)*D.n t)
  rwa [hw,add_comm (D.forward i)] at hh

theorem Ready.internals (i : I) :
    ∃ y : ↥(D.last i) → Seed (Fin a) (Fin b), ∀ z : T → Seed (Fin a) (Fin b),
      (∀ t : ↥(D.last i), z t.val = y t) →
      Stock (D.least i z) (D.width i+D.inward i)
        (fun x y => x.val < a-D.size i ∧ y.val < D.tailSlot b i) := by
  have he : (∑ t : ↥(D.last i), D.n t.val) = D.width i := by
    unfold width
    simpa only [attach_eq_univ] using sum_attach (D.last i) D.n
  obtain ⟨y,hy⟩ := secondary (fun t : ↥(D.last i) => D.n t.val) (fun _ => h.pos _)
    (Nat.sub_le a (D.size i)) (by unfold tailSlot;omega : D.tailSlot b i ≤ b)
    (he.le.trans (h.inside i)) (fun t => by
      have := h.side i _ t.property
      unfold tailSlot;omega)
  refine ⟨y,fun z hz => ?_⟩
  have hv := D.use_all i z
  have hh := hy (D.least i z) (fun t p hp => by rw [← hz];exact hv.line _ _ hp)
    (fun t p q hp hq => by
      rw [← hz]
      exact hv.side _ ((D.last_iff _ _).mp t.property).1 p q hp hq)
  have hw : (∑ t : ↥(D.last i), (D.n t.val-1)^2) = D.inward i := by
    unfold inward
    simpa only [attach_eq_univ] using sum_attach (D.last i) (fun t => (D.n t-1)^2)
  rwa [sum_add_distrib,he,hw] at hh

end Plan

end Cluster

end RankCompetition.TR05.Jet
