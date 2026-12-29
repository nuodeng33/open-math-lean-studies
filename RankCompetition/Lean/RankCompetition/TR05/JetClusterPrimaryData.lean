module

public import RankCompetition.TR05.JetCircuitSeparation
public import RankCompetition.TR05.JetCircuitGeneric

/-!
Each cluster has its own right coordinates. On these coordinates we test
its radial coefficients together with the left coefficients of the other clusters.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.Primary

open Circuit RankCompetition.TR05.Group

variable {T : Type} {a b k : ℕ} {n : T → ℕ}

abbrev Label (n : T → ℕ) := Σ t, Fin (n t)
abbrev Other (n : T → ℕ) (t : T) := {i : Label n // i.1 ≠ t}
abbrev Slot (n : T → ℕ) (t : T) := Option (Other n t) × Fin (n t)
abbrev Input (n : T → ℕ) (a : ℕ) := Label n → Fin a → ℝ

theorem label_card [Fintype T] (n : T → ℕ) :
    Fintype.card (Label n) = ∑ t, n t := by simp [Label]

theorem other_card [Fintype T] (n : T → ℕ) (t : T) :
    Fintype.card (Option (Other n t)) = (∑ s, n s) - n t + 1 := by
  let e : {i : Label n // i.1 = t} ≃ Fin (n t) :=
    { toFun := fun i => i.val.2.cast (congrArg n i.property)
      invFun := fun p => ⟨⟨t,p⟩,rfl⟩
      left_inv := by rintro ⟨⟨s,p⟩,h⟩; change s = t at h; subst s; rfl
      right_inv := fun p => rfl }
  have he := Fintype.card_congr e
  rw [Fintype.card_fin] at he
  rw [Fintype.card_option]
  change Fintype.card {i : Label n // ¬ i.1 = t} + 1 = _
  rw [Fintype.card_subtype_compl,he,label_card]

variable (k) (Y : Label n ↪ Fin b)

def seed (X : Input n a) (t : T) : Seed (Fin a) (Fin b) :=
  ((fun x => package (n t) fun p => if x.val < k then X ⟨t,p⟩ x else 0,
    fun y => package (n t) fun q => basisPoint (Y ⟨t,q⟩) y),0)

theorem left (X : Input n a) (t : T) {p : ℕ} (hp : p < n t) (x : Fin a) :
    dx (seed k Y X t) p x = if x.val < k then X ⟨t,⟨p,hp⟩⟩ x else 0 :=
  package_coeff _ (fun l => if x.val < k then X ⟨t,l⟩ x else 0) ⟨p,hp⟩

theorem right (X : Input n a) (t : T) {q : ℕ} (hq : q < n t) :
    dy (seed k Y X t) q = basisPoint (Y ⟨t,⟨q,hq⟩⟩) :=
  funext fun y => package_coeff _ (fun l => basisPoint (Y ⟨t,l⟩) y) ⟨q,hq⟩

def packet (t : T) (X : Input n a) : Slot n t → Grid (Fin a) (Fin b)
  | (none,q) => line (seed k Y X t) q.val
  | (some i,q) => outer (dx (seed k Y X i.val.1) i.val.2.val) (dy (seed k Y X t) q.val)

theorem mixed_poly (s t : T) {p q : ℕ} (hp : p < n s) (hq : q < n t) :
    PMap (fun X : Input n a =>
      outer (dx (seed k Y X s) p) (dy (seed k Y X t) q)) := by
  apply poly_pi
  intro v
  simp only [outer,left k Y _ _ hp,right k Y _ _ hq]
  split
  · exact (IsPoly.linear (⟨⟨fun X => X ⟨s,⟨p,hp⟩⟩ v.1,fun _ _ => rfl⟩,
      fun _ _ => rfl⟩ : Input n a →ₗ[ℝ] ℝ)).mul (.const _)
  · exact .const _

theorem packet_poly (t : T) (z : Slot n t) :
    PMap (fun X : Input n a => packet k Y t X z) := by
  rcases z with ⟨_ | i,q⟩
  · simp_rw [packet,convolution]
    refine PMap.sum _ (z:=fun l X =>
      outer (dx (seed k Y X t) l) (dy (seed k Y X t) (q.val-l))) ?_
    intro l hl
    have := mem_range.mp hl
    exact mixed_poly k Y t t (by omega) (by omega)
  · exact mixed_poly k Y _ _ i.val.2.isLt q.isLt

end RankCompetition.TR05.Jet.Cluster.Primary
