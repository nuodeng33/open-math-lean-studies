import SecondFiniteChart22Data
namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type} [CommRing A] [Algebra ℚ A]
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
theorem chart22Edge36_checked : secondIdealCheck 41 chart22Val842 chart22Val1035 chart22Val815 chart22Val1036=true := by decide +kernel
theorem chart22Edge36_sound (x:ℕ→A) : evalR 41 x chart22Val842-evalR 41 x chart22Val1035=evalR 41 x chart22Val815*evalR 41 x chart22Val1036 :=
  secondIdealCheck_sound 41 x chart22Val842 chart22Val1035 chart22Val815 chart22Val1036 chart22Edge36_checked
theorem chart22Edge37_checked : secondIdealCheck 41 chart22Val731 chart22Val731 chart22Val815 chart22Val12=true := by decide +kernel
theorem chart22Edge37_sound (x:ℕ→A) : evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val815*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val731 chart22Val731 chart22Val815 chart22Val12 chart22Edge37_checked
theorem chart22Edge38_checked : secondIdealCheck 41 chart22Val807 chart22Val807 chart22Val815 chart22Val12=true := by decide +kernel
theorem chart22Edge38_sound (x:ℕ→A) : evalR 41 x chart22Val807-evalR 41 x chart22Val807=evalR 41 x chart22Val815*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val807 chart22Val807 chart22Val815 chart22Val12 chart22Edge38_checked
theorem chart22Edge39_checked : secondIdealCheck 41 chart22Val844 chart22Val844 chart22Val815 chart22Val12=true := by decide +kernel
theorem chart22Edge39_sound (x:ℕ→A) : evalR 41 x chart22Val844-evalR 41 x chart22Val844=evalR 41 x chart22Val815*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val844 chart22Val844 chart22Val815 chart22Val12 chart22Edge39_checked
theorem chart22Edge40_checked : secondIdealCheck 41 chart22Val12 chart22Val12 chart22Val803 chart22Val12=true := by decide +kernel
theorem chart22Edge40_sound (x:ℕ→A) : evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val803*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val12 chart22Val12 chart22Val803 chart22Val12 chart22Edge40_checked
theorem chart22Edge41_checked : secondIdealCheck 41 chart22Val803 chart22Val12 chart22Val803 chart22Val50=true := by decide +kernel
theorem chart22Edge41_sound (x:ℕ→A) : evalR 41 x chart22Val803-evalR 41 x chart22Val12=evalR 41 x chart22Val803*evalR 41 x chart22Val50 :=
  secondIdealCheck_sound 41 x chart22Val803 chart22Val12 chart22Val803 chart22Val50 chart22Edge41_checked
theorem chart22Edge42_checked : secondIdealCheck 41 chart22Val1035 chart22Val1035 chart22Val803 chart22Val12=true := by decide +kernel
theorem chart22Edge42_sound (x:ℕ→A) : evalR 41 x chart22Val1035-evalR 41 x chart22Val1035=evalR 41 x chart22Val803*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val1035 chart22Val1035 chart22Val803 chart22Val12 chart22Edge42_checked
theorem chart22Edge43_checked : secondIdealCheck 41 chart22Val731 chart22Val731 chart22Val803 chart22Val12=true := by decide +kernel
theorem chart22Edge43_sound (x:ℕ→A) : evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val803*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val731 chart22Val731 chart22Val803 chart22Val12 chart22Edge43_checked
theorem chart22Edge44_checked : secondIdealCheck 41 chart22Val807 chart22Val807 chart22Val803 chart22Val12=true := by decide +kernel
theorem chart22Edge44_sound (x:ℕ→A) : evalR 41 x chart22Val807-evalR 41 x chart22Val807=evalR 41 x chart22Val803*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val807 chart22Val807 chart22Val803 chart22Val12 chart22Edge44_checked
theorem chart22Edge45_checked : secondIdealCheck 41 chart22Val844 chart22Val844 chart22Val803 chart22Val12=true := by decide +kernel
theorem chart22Edge45_sound (x:ℕ→A) : evalR 41 x chart22Val844-evalR 41 x chart22Val844=evalR 41 x chart22Val803*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val844 chart22Val844 chart22Val803 chart22Val12 chart22Edge45_checked
theorem chart22Edge46_checked : secondIdealCheck 41 chart22Val814 chart22Val814 chart22Val803 chart22Val12=true := by decide +kernel
theorem chart22Edge46_sound (x:ℕ→A) : evalR 41 x chart22Val814-evalR 41 x chart22Val814=evalR 41 x chart22Val803*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val814 chart22Val814 chart22Val803 chart22Val12 chart22Edge46_checked
#print axioms chart22Edge36_sound
end
end MF25.ReflectionSixthPacket.RatJet
