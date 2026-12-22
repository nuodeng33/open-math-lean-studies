module

public import StructureCompetition.BinaryForms.Angular
public import Mathlib.Data.Set.Card

/-! The exact period convention counts projective roots, including the point at infinity. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

def directions (d : ℕ) (P : ℝ[X]) := {t ∈ period | traceForm d P t=0}
def contacts (d : ℕ) (P : ℝ[X]) := {t ∈ period | Active d P t}
def critical (d : ℕ) (P : ℝ[X]) := directions d (rotor d P)

theorem vertical_value (d : ℕ) (P : ℝ[X]) : traceForm d P (π/2)=P.coeff d := by
  rw [traceForm,cos_pi_div_two,sin_pi_div_two,hom_vertical,one_pow,mul_one]

theorem antipodal (d : ℕ) (P : ℝ[X]) (t : ℝ) :
    traceForm d P (t+π)=(-1:ℝ)^d*traceForm d P t := by
  unfold traceForm
  rw [cos_add_pi,sin_add_pi,←neg_one_mul,←neg_one_mul (sin t),hom_scale]

theorem affine_or_vertical (h : Form d P) (hne : P≠0) {t : ℝ} (ht : t∈directions d P) :
    t ∈ arctan '' (P.roots.toFinset : Set ℝ) ∨ (t=π/2 ∧ P.coeff d=0) := by
  obtain ⟨⟨a,b⟩,he⟩ := ht
  rcases b.eq_or_lt with rfl|hb
  · exact .inr ⟨rfl,(vertical_value d P).symm.trans he⟩
  have hc := (cos_pos_of_mem_Ioo ⟨a,hb⟩).ne'
  rw [trace_affine h hc] at he
  refine .inl ⟨tan t,?_,arctan_tan a hb⟩
  exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr
    ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hc)))

theorem direction_count (h : Form d P) (hne : P≠0) :
    (directions d P).Finite ∧ (directions d P).ncard ≤ d := by
  let S := arctan '' (P.roots.toFinset : Set ℝ)
  have hs : S.Finite := P.roots.toFinset.finite_toSet.image _
  have hc : S.ncard≤P.natDegree :=
    (Set.ncard_image_le P.roots.toFinset.finite_toSet).trans
      ((Set.ncard_coe_finset _).trans_le (P.roots.toFinset_card_le.trans (card_roots' _)))
  by_cases he : P.coeff d=0
  · have hv : P.natDegree<d := lt_of_le_of_ne h (fun e => by
      rw [←e,coeff_natDegree] at he
      exact leadingCoeff_ne_zero.mpr hne he)
    have hi : directions d P ⊆ insert (π/2) S := by
      intro t ht
      rcases affine_or_vertical h hne ht with a|⟨b,_⟩
      · exact Set.mem_insert_of_mem _ a
      exact b.symm ▸ Set.mem_insert _ _
    exact ⟨(hs.insert _).subset hi,(Set.ncard_le_ncard hi (hs.insert _)).trans
      ((Set.ncard_insert_le _ _).trans (by omega))⟩
  have hi : directions d P ⊆ S := fun _ ht =>
    (affine_or_vertical h hne ht).resolve_right (fun a => he a.2)
  exact ⟨hs.subset hi,(Set.ncard_le_ncard hi hs).trans (hc.trans h)⟩

theorem contacts_critical (h : Form d P) (hf : Feasible d P) :
    contacts d P ⊆ critical d P :=
  fun _ ht => ⟨ht.1,contact_stationary h hf ht.2⟩

theorem contact_count (h : Form d P) (hf : Feasible d P) (hn : Nonconstant d P) :
    (contacts d P).Finite ∧ (contacts d P).ncard ≤ d := by
  have hs := contacts_critical h hf
  have hc := direction_count h.rotor (rotor_ne_zero h hn)
  exact ⟨hc.1.subset hs,(Set.ncard_le_ncard hs hc.1).trans hc.2⟩

end
end StructureCompetition.BinaryForms
