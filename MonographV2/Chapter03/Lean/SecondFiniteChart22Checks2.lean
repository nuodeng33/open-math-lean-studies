import SecondFiniteChart22Data
namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type} [CommRing A] [Algebra ℚ A]
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
theorem chart22Edge24_checked : secondIdealCheck 41 chart22Val1031 chart22Val1034 chart22Val281 chart22Val1034=true := by decide +kernel
theorem chart22Edge24_sound (x:ℕ→A) : evalR 41 x chart22Val1031-evalR 41 x chart22Val1034=evalR 41 x chart22Val281*evalR 41 x chart22Val1034 :=
  secondIdealCheck_sound 41 x chart22Val1031 chart22Val1034 chart22Val281 chart22Val1034 chart22Edge24_checked
theorem chart22Edge25_checked : secondIdealCheck 41 chart22Val107 chart22Val12 chart22Val120 chart22Val555=true := by decide +kernel
theorem chart22Edge25_sound (x:ℕ→A) : evalR 41 x chart22Val107-evalR 41 x chart22Val12=evalR 41 x chart22Val120*evalR 41 x chart22Val555 :=
  secondIdealCheck_sound 41 x chart22Val107 chart22Val12 chart22Val120 chart22Val555 chart22Edge25_checked
theorem chart22Edge26_checked : secondIdealCheck 41 chart22Val727 chart22Val727 chart22Val120 chart22Val12=true := by decide +kernel
theorem chart22Edge26_sound (x:ℕ→A) : evalR 41 x chart22Val727-evalR 41 x chart22Val727=evalR 41 x chart22Val120*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val727 chart22Val727 chart22Val120 chart22Val12 chart22Edge26_checked
theorem chart22Edge27_checked : secondIdealCheck 41 chart22Val1027 chart22Val803 chart22Val120 chart22Val727=true := by decide +kernel
theorem chart22Edge27_sound (x:ℕ→A) : evalR 41 x chart22Val1027-evalR 41 x chart22Val803=evalR 41 x chart22Val120*evalR 41 x chart22Val727 :=
  secondIdealCheck_sound 41 x chart22Val1027 chart22Val803 chart22Val120 chart22Val727 chart22Edge27_checked
theorem chart22Edge28_checked : secondIdealCheck 41 chart22Val1033 chart22Val842 chart22Val120 chart22Val811=true := by decide +kernel
theorem chart22Edge28_sound (x:ℕ→A) : evalR 41 x chart22Val1033-evalR 41 x chart22Val842=evalR 41 x chart22Val120*evalR 41 x chart22Val811 :=
  secondIdealCheck_sound 41 x chart22Val1033 chart22Val842 chart22Val120 chart22Val811 chart22Edge28_checked
theorem chart22Edge29_checked : secondIdealCheck 41 chart22Val12 chart22Val12 chart22Val120 chart22Val12=true := by decide +kernel
theorem chart22Edge29_sound (x:ℕ→A) : evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val120*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val12 chart22Val12 chart22Val120 chart22Val12 chart22Edge29_checked
theorem chart22Edge30_checked : secondIdealCheck 41 chart22Val731 chart22Val731 chart22Val120 chart22Val12=true := by decide +kernel
theorem chart22Edge30_sound (x:ℕ→A) : evalR 41 x chart22Val731-evalR 41 x chart22Val731=evalR 41 x chart22Val120*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val731 chart22Val731 chart22Val120 chart22Val12 chart22Edge30_checked
theorem chart22Edge31_checked : secondIdealCheck 41 chart22Val1030 chart22Val807 chart22Val120 chart22Val731=true := by decide +kernel
theorem chart22Edge31_sound (x:ℕ→A) : evalR 41 x chart22Val1030-evalR 41 x chart22Val807=evalR 41 x chart22Val120*evalR 41 x chart22Val731 :=
  secondIdealCheck_sound 41 x chart22Val1030 chart22Val807 chart22Val120 chart22Val731 chart22Edge31_checked
theorem chart22Edge32_checked : secondIdealCheck 41 chart22Val1034 chart22Val844 chart22Val120 chart22Val813=true := by decide +kernel
theorem chart22Edge32_sound (x:ℕ→A) : evalR 41 x chart22Val1034-evalR 41 x chart22Val844=evalR 41 x chart22Val120*evalR 41 x chart22Val813 :=
  secondIdealCheck_sound 41 x chart22Val1034 chart22Val844 chart22Val120 chart22Val813 chart22Edge32_checked
theorem chart22Edge33_checked : secondIdealCheck 41 chart22Val12 chart22Val12 chart22Val815 chart22Val12=true := by decide +kernel
theorem chart22Edge33_sound (x:ℕ→A) : evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val815*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val12 chart22Val12 chart22Val815 chart22Val12 chart22Edge33_checked
theorem chart22Edge34_checked : secondIdealCheck 41 chart22Val727 chart22Val12 chart22Val815 chart22Val258=true := by decide +kernel
theorem chart22Edge34_sound (x:ℕ→A) : evalR 41 x chart22Val727-evalR 41 x chart22Val12=evalR 41 x chart22Val815*evalR 41 x chart22Val258 :=
  secondIdealCheck_sound 41 x chart22Val727 chart22Val12 chart22Val815 chart22Val258 chart22Edge34_checked
theorem chart22Edge35_checked : secondIdealCheck 41 chart22Val803 chart22Val803 chart22Val815 chart22Val12=true := by decide +kernel
theorem chart22Edge35_sound (x:ℕ→A) : evalR 41 x chart22Val803-evalR 41 x chart22Val803=evalR 41 x chart22Val815*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val803 chart22Val803 chart22Val815 chart22Val12 chart22Edge35_checked
#print axioms chart22Edge24_sound
end
end MF25.ReflectionSixthPacket.RatJet
