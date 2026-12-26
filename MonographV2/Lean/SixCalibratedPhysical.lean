import SixTau00Chart
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section

/-- Common physical consumer for every original central/outer/cone
calibration. The actual same 720-node graph, actual 25 fixed output
slots, both original product scalings and all four free output slots
are retained. No box-specific numerical computation occurs here. -/
theorem sixTau_calibrated_graph_computes (a:Fin 33→ℝ) (x:ℕ→ℝ)
    (R c γ:ℝ) (hR:R≠0)
    (h32:a 32=1) (h31:a 31=0) (h30:a 30=0) (h29:a 29=1)
    (ht:x 11=γ^2*R^3) (hk:x 37= -c*γ^2*R^4)
    (hs:∀ i:Fin 25,x (12+i.val)=sixNormSlots R a (sixTauExternalSlot i))
    (hz:∀ i:Fin 12,sixTauActualResidual x i=0):
    Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a):=by
  have hslot (i:Fin 25):sixTauRealY x (sixTauExternalSlot i)=
      sixNormSlots R a (sixTauExternalSlot i):=by
    rw [sixTauRealY_external]
    exact hs i
  let E:Fin 33→ℝ:=sixNormSlots R a-sixTauRealY x
  obtain ⟨hy32,hy31,hy30,hy29,_⟩:=sixTauRealY_top x
  have hE:∀ k:Fin 33,¬freeSlot k.val→E k=0:=by
    intro k hkfree
    change sixNormSlots R a k-sixTauRealY x k=0
    rcases sixTauExternalSlot_cover k hkfree with h|h|h|h|⟨i,h⟩
    · subst k; norm_num [sixNormSlots,h32,hy32]
    · subst k; norm_num [sixNormSlots,h31,hy31]
    · subst k; norm_num [sixNormSlots,h30,hy30]
    · subst k; norm_num [sixNormSlots,h29,hy29]
    · rw [←h,←hslot i,sub_self]
  have hphys:=sixTau_graph_root_physical_with_free x R c γ ht hk hz E hE
  have hsum:sixTauRealY x+E=sixNormSlots R a:=by dsimp [E]; abel
  rw [hsum] at hphys
  exact sixNormSlots_recover R c γ a hR h31 hphys

#print axioms sixTau_calibrated_graph_computes
end
end ChapterSixVolume
