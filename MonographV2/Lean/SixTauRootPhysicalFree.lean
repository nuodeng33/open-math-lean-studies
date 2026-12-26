import SixTauRootPhysical
import SixPhysicalFree
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
theorem sixTau_graph_root_physical_with_free (x:ℕ→ℝ) (R c γ:ℝ)
    (ht:x 11=γ^2*R^3) (hk:x 37= -c*γ^2*R^4)
    (hz:∀ i:Fin 12,sixTauActualResidual x i=0)
    (E:Fin 33→ℝ) (hE:∀ k:Fin 33,¬freeSlot k.val→E k=0):
    Computes (inputs ℝ) 6 (decodeSlots (evenGenerator R c) (oddGenerator R γ) (sixTauRealY x+E)):=by
  obtain ⟨h32,h31,h30,h29,h27⟩:=sixTauRealY_top x
  apply sixB_physical_with_free R c γ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10) (x 12)
    (sixTauRealY x) E hE h32 h31 h30 h29 h27
  rw [←ht,←hk]
  change (∀ k:Fin 34,sixWActive k.val→sixTauRealW x k=
    sixW_A (sixTauRealW x)*padSlots (sixTauRealT x) k+
    sixW_C (sixTauRealW x) (sixTauRealT x)*padSlots (sixHvec (x 8) (sixTauZ x)) k) ∧
    (∀ k:Fin 22,sixJDActive k.val→padSlots (sixTauRealF x) k-
      slotConvolution (x 11) (x 37) (sixTauRealJD x).J (sixTauRealJD x).D k=
      (sixTauRealJD x).w*padSlots (sixTauRealT x) k+
      (sixTauRealJD x).wh*padSlots (sixHvec (x 8) (sixTauZ x)) k)
  constructor
  · intro k h
    have hlt:k.val<13:=by unfold sixWActive at h; omega
    have hzero:=sixTauWraw_zero_from_graph x hz ⟨k.val,hlt⟩ h
    rw [sixTauWraw_meaning x ⟨k.val,hlt⟩] at hzero
    linarith
  · intro k h
    have hlt:k.val<21:=by unfold sixJDActive at h; omega
    have hzero:=sixTauJDraw_zero_from_graph x hz ⟨k.val,hlt⟩ h
    rw [sixTauJDraw_meaning x ⟨k.val,hlt⟩] at hzero
    linarith


#print axioms sixTau_graph_root_physical_with_free
end
end ChapterSixVolume
