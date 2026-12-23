module

public import StructureCompetition.SignedGluing.Sharp

/-!
# The unsigned test and the fixed-prefix product distance

FIVE-JOINT.md §2. The fixed-prefix comparison is scalar in the
leading polynomial. Every old octic shift is available exactly at the
fixed prefix.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def gammaImage (P : Prefix) : Set Ambient :=
  {x | ∃ f, MarkValue P f ∧ x = coefficients f}

def gammaDist (P : Prefix) (x : TrialSpace) := Metric.infDist x.1 (gammaImage P)

def lossFactor (η : ℝ) := max 1 |η|⁻¹

variable {P : Prefix} {x y : TrialSpace} {e : ℝ}

theorem gamma_nonempty (P : Prefix) : (gammaImage P).Nonempty := by
  obtain ⟨p,_,hp,_⟩ := trivial_over P
  exact ⟨_,p,hp,rfl⟩

theorem gamma_close (x : TrialSpace) (h : overPrefix P y) :
    gammaDist P x ≤ dist x y := by
  obtain ⟨f,g,hf,_,rfl⟩ := h
  rw [Prod.dist_eq]
  exact (Metric.infDist_le_dist_of_mem (show coefficients f ∈ gammaImage P from
    ⟨f,hf,rfl⟩)).trans (le_max_left _ _)

theorem TestPoint.lower (h : TestPoint P x) : rhoUnsigned x ≤ gammaDist P x := by
  obtain ⟨_,f,g,hf,rfl⟩ := h
  apply (Metric.le_infDist (gamma_nonempty P)).mpr
  rintro _ ⟨p,hp,rfl⟩
  have hx := mark_readout hp hf.old
  have hm : packed p g ∈ cappedFive :=
    ⟨p,g,hx.1.le,hx.2.1.le,hx.2.2,rfl⟩
  have hu := Metric.infDist_le_dist_of_mem (x:=packed f g) hm
  rw [packed,packed,Prod.dist_eq] at hu
  simpa only [packed,dist_self,max_eq_left dist_nonneg,rhoUnsigned] using hu

theorem TestPoint.unit_head (h : TestPoint P x) : threshold x = 1 := by
  obtain ⟨_,f,g,hf,rfl⟩ := h
  change min |f.coeff 24| |g.coeff 8| = 1
  rw [hf.standard.topF,show g.coeff 8 = 1 from hf.oct.2,abs_one,min_self]

theorem TestPoint.unsigned (h : TestPoint P x) (he : rhoUnsigned x < e) (hs : e ≤ 1) :
    ∃ σ, rhoFive σ x < e := by
  rw [unsigned_min (he.trans_le (hs.trans_eq h.unit_head.symm))] at he
  rcases min_lt_iff.mp he with hl|hr
  · exact ⟨true,hl⟩
  exact ⟨false,hr⟩

end
end StructureCompetition.SignedGluing
