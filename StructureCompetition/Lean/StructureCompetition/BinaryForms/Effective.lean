module

public import StructureCompetition.BinaryForms.InteriorExclusion

/-! The quantitative argument proves harmonicity from balance, the critical count and a strict majority of contacts. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ}

theorem CriticalFrame.effective (h : CriticalFrame d P b S) (hd : 10^6≤d)
    (hb : Balanced d P) (hc : d<2*(contacts d P).ncard) :
    Harmonic d P := by
  obtain ⟨A,ha⟩ := fourier_data (by omega : 0<d) h.form
  obtain ⟨k,g⟩ := dominant_exists d A
  by_contra hn
  have ht := (g.high_excluded ha h hd hb hn).2
  have hl := g.low_excluded ha h hd hb hc
  exact g.interior_excluded ha h hd hb ⟨hl.le,ht.le⟩

theorem Balanced.effective (hb : Balanced d P) (hd : 10^6≤d)
    (hr : (critical d P).ncard=d) (hc : d<2*(contacts d P).ncard) :
    Harmonic d P := by
  obtain ⟨hp,hu,_⟩ := supporting_iff.mpr hb
  have hn := varies_of_critical (by omega : 0<d) hp hr
  obtain ⟨b,S,h⟩ := make_frame hp hu hn hr
  exact h.effective hd hb hc

theorem LocalMaximum.effective (hm : LocalMaximum d P) (hd : 10^6≤d)
    (hr : (critical d P).ncard=d) : ∃ a : ℝ, P=wave d a := by
  have hn := varies_of_critical (by omega : 0<d) hm.1 hr
  exact hm.balanced.effective hd hr (hm.contact_lower hn (by omega))

theorem LocalMaximum.effective_nonconstant (hm : LocalMaximum d P) (hd : 10^6≤d)
    (hn : Nonconstant d P) : Harmonic d P :=
  hm.effective hd (hm.critical_count hn (by omega))

end
end StructureCompetition.BinaryForms
