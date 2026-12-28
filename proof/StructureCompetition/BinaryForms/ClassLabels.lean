module

public import StructureCompetition.BinaryForms.Codes

/-! Every critical form has a unique label, and each label is realized by an actual balanced form. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {z : Bool}

theorem CriticalPoint.rep (h : CriticalPoint d P) (hd : 3≤d) :
    ∃ k z, (k,z)∈labels d ∧ Represents d P k z := by
  rcases (critical_cases hd).mp h with
    ⟨n,rfl,hp⟩|⟨s,hs,a,ha,rfl⟩|⟨s,hs,t,ht,ho,a,b,ha,hb,rfl⟩|⟨j,e,s,a,he,ha,rfl⟩
  · refine ⟨0,true,(labels_mem hd).mpr (.inl ⟨rfl,even_two_mul _,rfl⟩),?_⟩
    rcases hp with rfl|rfl
    · exact radial_rep n
    simpa using (radial_rep n).signed (radial_spectral n) (show |(-1:ℝ)|=1 by simp)
  · let m := decide (Even d)
    have eq : Even d ↔ m=true := decide_eq_true_iff.symm
    exact ⟨1,m,(labels_mem hd).mpr (.inr (.inl ⟨rfl,eq⟩)),
      (axis_rep (by omega) hs eq).signed (axis_spectral _ _) ha⟩
  · obtain ⟨u,h₁,h₂⟩ := axes_rep hd hs ht ho ha hb
    exact ⟨2,u,(labels_mem hd).mpr (.inr (.inr (.inl ⟨rfl,fun eq => (h₁.mp eq).1⟩))),h₂⟩
  obtain ⟨u,rfl⟩ : ∃ u, e=orientation u := by
    rcases eq_or_eq_neg_of_abs_eq he.abs with rfl|rfl
    · exact ⟨true,rfl⟩
    exact ⟨false,rfl⟩
  exact ⟨j,u,(labels_mem hd).mpr (.inr (.inr (.inr he))),
    (regular_rep he _).signed (regular_spectral he _) ha⟩

theorem label_realized (hd : 3≤d) (hl : (k,z)∈labels d) :
    ∃ P, CriticalPoint d P ∧ Represents d P k z := by
  have h₀ : (0:ℝ)∈period := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rcases (labels_mem hd).mp hl with ⟨rfl,he,rfl⟩|⟨rfl,he⟩|⟨rfl,he⟩|he
  · obtain ⟨n,hn⟩ := he
    rw [←two_mul] at hn
    subst d
    exact ⟨_,(radial_support (Nat.lt_succ_self (2*n))).critical,radial_rep _⟩
  · have hh : Support d (axis d 0) {0} (fun _ => 1) := by
      simpa using axis_support d h₀ abs_one
    exact ⟨_,hh.critical,axis_rep (by omega) h₀ he⟩
  · have ho : cos (0-π/2)=0 := by simp
    have hz : |orientation z|=1 := by cases z <;> simp [orientation]
    obtain ⟨b,hb,hr⟩ := axes_rep hd h₀ vertical_mem ho abs_one hz
    have eq : b=z := by
      apply Bool.eq_iff_iff.mpr
      rw [hb]
      cases z with
      | false => norm_num [orientation]
      | true => simp [orientation,he rfl]
    subst b
    exact ⟨_,(axes_support (by omega : 2≤d) h₀ vertical_mem ho abs_one hz).critical,hr⟩
  exact ⟨_,critical_iff.mpr (regular_balanced he 0),regular_rep he 0⟩

end
end StructureCompetition.BinaryForms
