import O4V2Center
import O4V2Index
/-! # The unconditional §5 example in the original model -/
namespace MAIS.O4.V2.Pencil

theorem physical_certified :
    Certified (O4FirstCap.frontier 3 2 (3/4) (1/2)) := by
  obtain ⟨b,hb,hn,hP⟩ := Center.physical_value
  exact physical hb hn hP

#print axioms physical_certified
end MAIS.O4.V2.Pencil

