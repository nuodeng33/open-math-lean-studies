module

public import RankCompetition.TR05.JetClusterView
public import RankCompetition.TR05.JetCircuitSeparation

/-!
Realize all native tangent strips in a receiver before assigning the two classes of incoming columns.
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
variable [Fintype T] {D : Plan I T}

theorem Ready.arrange (h : D.Ready a b r) (i : I)
    (u : ↥(D.own i) → Seed A B) (x : ↥(D.first i) → Seed A B)
    (y : ↥(D.last i) → Seed A B) :
    ∃ z : T → Seed A B, (∀ t : ↥(D.own i), z t.val = u t) ∧
      (∀ t : ↥(D.first i), z t.val = x t) ∧
      (∀ t : ↥(D.last i), z t.val = y t) ∧ (∀ t ∉ D.used i, z t=0) := by
  let z := fun t => if h₁ : t∈D.own i then u ⟨t,h₁⟩ else
    if h₂ : t∈D.first i then x ⟨t,h₂⟩ else if h₃ : t∈D.last i then y ⟨t,h₃⟩ else 0
  refine ⟨z,fun t => by simp [z,t.property],?_,?_,?_⟩
  · intro t
    have hn := disjoint_left.mp (h.separate₀ i).symm t.property
    simp [z,hn,t.property]
  · intro t
    have hn := disjoint_left.mp (h.separate₁ i).symm t.property
    rw [mem_union,not_or] at hn
    simp [z,t.property,hn.1,hn.2]
  intro t ht
  simp only [used,mem_union,not_or] at ht
  simp [z,ht.1.1,ht.1.2,ht.2]

def tailSlot (D : Plan I T) (b : ℕ) (i : I) := b-D.size i-D.prior i

theorem Ready.left_axes (h : D.Ready a b r) (ha : 0<a) (hb : 0<b) (i : I) :
    ∃ u : ↥(D.own i) → Seed (Fin a) (Fin b), ∀ (z : T → Seed (Fin a) (Fin b)),
      (∀ t : ↥(D.own i), z t.val = u t) →
      Stock (D.least i z) (a*b-(a-D.size i)*(b-D.size i))
        (fun x y => a-D.size i ≤ x.val ∨ b-D.size i ≤ y.val) := by
  have he : Fintype.card (Σ t : ↥(D.own i), Fin (D.n t.val)) = D.size i := by
    simp only [Fintype.card_sigma,Fintype.card_fin,size]
    simpa only [attach_eq_univ] using sum_attach (D.own i) D.n
  let e := Fintype.equivFinOfCardEq he
  let slot (t : ↥(D.own i)) (p : ℕ) := if hp : p<D.n t.val then
    (e ⟨t,⟨p,hp⟩⟩).val else 0
  let u := fun t : ↥(D.own i) =>
    sample (late ha ∘ slot t) (late hb ∘ slot t) (D.n t.val)
  refine ⟨u,fun z hz => ?_⟩
  have hc := h.room i
  have hh := D.use_all i z
  have hs : Stock (D.least i z)
      (Fintype.card (Fin a)*Fintype.card (Fin b) -
      (Fintype.card (Fin a)-D.size i)*(Fintype.card (Fin b)-D.size i))
      (axes (late ha) (late hb) (D.size i)) := by
    apply axes_stock (late_distinct (h.fit i)) (late_distinct (by omega))
    · intro p hp y
      obtain ⟨⟨t,q⟩,eq⟩ := e.surjective ⟨p,hp⟩
      have h' := hh.ownX t.val ((D.own_iff i _).mp t.property) _ q.isLt (basisPoint y)
      rw [hz t] at h'
      unfold u at h'
      rw [read_x _ _ q.isLt,at_cell] at h'
      simpa only [Function.comp_apply,slot,dite_eq_left q.isLt,eq] using h'
    intro p hp x
    obtain ⟨⟨t,q⟩,eq⟩ := e.surjective ⟨p,hp⟩
    have h' := hh.ownY t.val ((D.own_iff i _).mp t.property) _ q.isLt (basisPoint x)
    rw [hz t] at h'
    unfold u at h'
    rw [read_y _ _ q.isLt,at_cell] at h'
    simpa only [Function.comp_apply,slot,dite_eq_left q.isLt,eq] using h'
  rw [Fintype.card_fin,Fintype.card_fin] at hs
  apply hs.relax
  rintro x y (⟨p,hp,rfl⟩|⟨p,hp,rfl⟩) <;> simp only [late] <;> omega

end Plan

end Cluster

end RankCompetition.TR05.Jet
