module

public import RankCompetition.TR05.JetCircuitChart

/-!
Sizes, summands, and realization of the full family with one common perturbation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}
open RankCompetition.TR05.Group.Block Plane

namespace Layout
variable (L : Layout I)

abbrev Extra := {i : I // L.extra i = true}
abbrev Labels := I ⊕ L.Extra

def width : L.Labels → ℕ
  | .inl i => L.s i
  | .inr _ => 1

variable [Fintype I] {a b : ℕ} {L} (H : L.Valid a b r)

theorem extra_count (L : Layout I) :
    (∑ i, if L.extra i then 1 else 0 : ℕ) = Fintype.card L.Extra := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  exact (Fintype.card_subtype _).symm

theorem label_count (L : Layout I) : Fintype.card L.Labels = ∑ i, L.multiplicity i := by
  have he : (∑ i, L.multiplicity i) = ∑ i, (1 + if L.extra i then 1 else 0 : ℕ) := by
    refine sum_congr rfl ?_
    intro i _
    rw [multiplicity]
    cases h : L.extra i <;> rfl
  rw [he,sum_add_distrib,extra_count,sum_const,smul_eq_mul,mul_one,card_univ]
  exact Fintype.card_sum

include H in
theorem Valid.width_pos (i : L.Labels) : 0 < L.width i := by
  cases i with
  | inl i => exact H.core i
  | inr => exact Nat.zero_lt_one

include H in
theorem Valid.width_add : ∑ i, L.width i = r := by
  rw [← H.count,Fintype.sum_sum_type]
  simp only [width,size,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,extra_count]

variable {n : Fin d → ℕ} {S : Finset (Fin d)} (T : Three S)
    (e : I ≃ Fin (n T.z)) (z : I → Seed (Fin (n T.x)) (Fin (n T.y)))

def physical (L : Layout I) (t : ℝ) : L.Labels → DataRow n S
  | .inl i => native T e (L.route t i) (z i)
  | .inr i => native T e (L.extraRoute t i) (lastSeed (z i))

theorem actual (p : Full n) :
    L.Sent z (fun t =>
      (columns (raw n S) H.width_pos (reducedRow L.width (physical T e z L t))).map
        (readBand T p e)) := by
  constructor
  · exact fun t i => supply (T:=T) (p:=p) (e:=e) (b:=L.width) (i:=Sum.inl i)
      H.width_pos (physical T e z L t) (L.route t i) (z i) rfl
  exact fun t i h => supply (T:=T) (p:=p) (e:=e) (b:=L.width) (i:=Sum.inr ⟨i,h⟩)
    H.width_pos (physical T e z L t) (L.extraRoute t i) (lastSeed (z i)) rfl

end Layout

end Circuit

end RankCompetition.TR05.Jet
