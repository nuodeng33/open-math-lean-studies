import SecondFiniteChart22Data
namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type} [CommRing A] [Algebra ℚ A]
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
theorem chart22Edge12_checked : secondIdealCheck 41 chart22Val1023 chart22Val1028 chart22Val484 chart22Val1029=true := by decide +kernel
theorem chart22Edge12_sound (x:ℕ→A) : evalR 41 x chart22Val1023-evalR 41 x chart22Val1028=evalR 41 x chart22Val484*evalR 41 x chart22Val1029 :=
  secondIdealCheck_sound 41 x chart22Val1023 chart22Val1028 chart22Val484 chart22Val1029 chart22Edge12_checked
theorem chart22Edge13_checked : secondIdealCheck 41 chart22Val12 chart22Val12 chart22Val484 chart22Val12=true := by decide +kernel
theorem chart22Edge13_sound (x:ℕ→A) : evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val484*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val12 chart22Val12 chart22Val484 chart22Val12 chart22Edge13_checked
theorem chart22Edge14_checked : secondIdealCheck 41 chart22Val806 chart22Val806 chart22Val484 chart22Val12=true := by decide +kernel
theorem chart22Edge14_sound (x:ℕ→A) : evalR 41 x chart22Val806-evalR 41 x chart22Val806=evalR 41 x chart22Val484*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val806 chart22Val806 chart22Val484 chart22Val12 chart22Edge14_checked
theorem chart22Edge15_checked : secondIdealCheck 41 chart22Val1021 chart22Val1030 chart22Val484 chart22Val807=true := by decide +kernel
theorem chart22Edge15_sound (x:ℕ→A) : evalR 41 x chart22Val1021-evalR 41 x chart22Val1030=evalR 41 x chart22Val484*evalR 41 x chart22Val807 :=
  secondIdealCheck_sound 41 x chart22Val1021 chart22Val1030 chart22Val484 chart22Val807 chart22Edge15_checked
theorem chart22Edge16_checked : secondIdealCheck 41 chart22Val1025 chart22Val1031 chart22Val484 chart22Val1032=true := by decide +kernel
theorem chart22Edge16_sound (x:ℕ→A) : evalR 41 x chart22Val1025-evalR 41 x chart22Val1031=evalR 41 x chart22Val484*evalR 41 x chart22Val1032 :=
  secondIdealCheck_sound 41 x chart22Val1025 chart22Val1031 chart22Val484 chart22Val1032 chart22Edge16_checked
theorem chart22Edge17_checked : secondIdealCheck 41 chart22Val210 chart22Val107 chart22Val281 chart22Val107=true := by decide +kernel
theorem chart22Edge17_sound (x:ℕ→A) : evalR 41 x chart22Val210-evalR 41 x chart22Val107=evalR 41 x chart22Val281*evalR 41 x chart22Val107 :=
  secondIdealCheck_sound 41 x chart22Val210 chart22Val107 chart22Val281 chart22Val107 chart22Edge17_checked
theorem chart22Edge18_checked : secondIdealCheck 41 chart22Val802 chart22Val727 chart22Val281 chart22Val727=true := by decide +kernel
theorem chart22Edge18_sound (x:ℕ→A) : evalR 41 x chart22Val802-evalR 41 x chart22Val727=evalR 41 x chart22Val281*evalR 41 x chart22Val727 :=
  secondIdealCheck_sound 41 x chart22Val802 chart22Val727 chart22Val281 chart22Val727 chart22Edge18_checked
theorem chart22Edge19_checked : secondIdealCheck 41 chart22Val1027 chart22Val1027 chart22Val281 chart22Val12=true := by decide +kernel
theorem chart22Edge19_sound (x:ℕ→A) : evalR 41 x chart22Val1027-evalR 41 x chart22Val1027=evalR 41 x chart22Val281*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val1027 chart22Val1027 chart22Val281 chart22Val12 chart22Edge19_checked
theorem chart22Edge20_checked : secondIdealCheck 41 chart22Val1028 chart22Val1033 chart22Val281 chart22Val1033=true := by decide +kernel
theorem chart22Edge20_sound (x:ℕ→A) : evalR 41 x chart22Val1028-evalR 41 x chart22Val1033=evalR 41 x chart22Val281*evalR 41 x chart22Val1033 :=
  secondIdealCheck_sound 41 x chart22Val1028 chart22Val1033 chart22Val281 chart22Val1033 chart22Edge20_checked
theorem chart22Edge21_checked : secondIdealCheck 41 chart22Val12 chart22Val12 chart22Val281 chart22Val12=true := by decide +kernel
theorem chart22Edge21_sound (x:ℕ→A) : evalR 41 x chart22Val12-evalR 41 x chart22Val12=evalR 41 x chart22Val281*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val12 chart22Val12 chart22Val281 chart22Val12 chart22Edge21_checked
theorem chart22Edge22_checked : secondIdealCheck 41 chart22Val806 chart22Val731 chart22Val281 chart22Val731=true := by decide +kernel
theorem chart22Edge22_sound (x:ℕ→A) : evalR 41 x chart22Val806-evalR 41 x chart22Val731=evalR 41 x chart22Val281*evalR 41 x chart22Val731 :=
  secondIdealCheck_sound 41 x chart22Val806 chart22Val731 chart22Val281 chart22Val731 chart22Edge22_checked
theorem chart22Edge23_checked : secondIdealCheck 41 chart22Val1030 chart22Val1030 chart22Val281 chart22Val12=true := by decide +kernel
theorem chart22Edge23_sound (x:ℕ→A) : evalR 41 x chart22Val1030-evalR 41 x chart22Val1030=evalR 41 x chart22Val281*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val1030 chart22Val1030 chart22Val281 chart22Val12 chart22Edge23_checked
#print axioms chart22Edge12_sound
end
end MF25.ReflectionSixthPacket.RatJet
