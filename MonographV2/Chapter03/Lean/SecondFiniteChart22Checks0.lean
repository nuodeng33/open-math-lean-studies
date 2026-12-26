import SecondFiniteChart22Data
namespace MF25.ReflectionSixthPacket.RatJet
noncomputable section
variable {A:Type} [CommRing A] [Algebra ℚ A]
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
theorem chart22Edge0_checked : secondIdealCheck 41 chart22Val469 chart22Val210 chart22Val13 chart22Val476=true := by decide +kernel
theorem chart22Edge0_sound (x:ℕ→A) : evalR 41 x chart22Val469-evalR 41 x chart22Val210=evalR 41 x chart22Val13*evalR 41 x chart22Val476 :=
  secondIdealCheck_sound 41 x chart22Val469 chart22Val210 chart22Val13 chart22Val476 chart22Edge0_checked
theorem chart22Edge1_checked : secondIdealCheck 41 chart22Val798 chart22Val802 chart22Val13 chart22Val803=true := by decide +kernel
theorem chart22Edge1_sound (x:ℕ→A) : evalR 41 x chart22Val798-evalR 41 x chart22Val802=evalR 41 x chart22Val13*evalR 41 x chart22Val803 :=
  secondIdealCheck_sound 41 x chart22Val798 chart22Val802 chart22Val13 chart22Val803 chart22Edge1_checked
theorem chart22Edge2_checked : secondIdealCheck 41 chart22Val1019 chart22Val1019 chart22Val13 chart22Val12=true := by decide +kernel
theorem chart22Edge2_sound (x:ℕ→A) : evalR 41 x chart22Val1019-evalR 41 x chart22Val1019=evalR 41 x chart22Val13*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val1019 chart22Val1019 chart22Val13 chart22Val12 chart22Edge2_checked
theorem chart22Edge3_checked : secondIdealCheck 41 chart22Val1020 chart22Val1023 chart22Val13 chart22Val1024=true := by decide +kernel
theorem chart22Edge3_sound (x:ℕ→A) : evalR 41 x chart22Val1020-evalR 41 x chart22Val1023=evalR 41 x chart22Val13*evalR 41 x chart22Val1024 :=
  secondIdealCheck_sound 41 x chart22Val1020 chart22Val1023 chart22Val13 chart22Val1024 chart22Edge3_checked
theorem chart22Edge4_checked : secondIdealCheck 41 chart22Val204 chart22Val12 chart22Val13 chart22Val18=true := by decide +kernel
theorem chart22Edge4_sound (x:ℕ→A) : evalR 41 x chart22Val204-evalR 41 x chart22Val12=evalR 41 x chart22Val13*evalR 41 x chart22Val18 :=
  secondIdealCheck_sound 41 x chart22Val204 chart22Val12 chart22Val13 chart22Val18 chart22Edge4_checked
theorem chart22Edge5_checked : secondIdealCheck 41 chart22Val470 chart22Val12 chart22Val13 chart22Val477=true := by decide +kernel
theorem chart22Edge5_sound (x:ℕ→A) : evalR 41 x chart22Val470-evalR 41 x chart22Val12=evalR 41 x chart22Val13*evalR 41 x chart22Val477 :=
  secondIdealCheck_sound 41 x chart22Val470 chart22Val12 chart22Val13 chart22Val477 chart22Edge5_checked
theorem chart22Edge6_checked : secondIdealCheck 41 chart22Val800 chart22Val806 chart22Val13 chart22Val807=true := by decide +kernel
theorem chart22Edge6_sound (x:ℕ→A) : evalR 41 x chart22Val800-evalR 41 x chart22Val806=evalR 41 x chart22Val13*evalR 41 x chart22Val807 :=
  secondIdealCheck_sound 41 x chart22Val800 chart22Val806 chart22Val13 chart22Val807 chart22Edge6_checked
theorem chart22Edge7_checked : secondIdealCheck 41 chart22Val1021 chart22Val1021 chart22Val13 chart22Val12=true := by decide +kernel
theorem chart22Edge7_sound (x:ℕ→A) : evalR 41 x chart22Val1021-evalR 41 x chart22Val1021=evalR 41 x chart22Val13*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val1021 chart22Val1021 chart22Val13 chart22Val12 chart22Edge7_checked
theorem chart22Edge8_checked : secondIdealCheck 41 chart22Val1022 chart22Val1025 chart22Val13 chart22Val1026=true := by decide +kernel
theorem chart22Edge8_sound (x:ℕ→A) : evalR 41 x chart22Val1022-evalR 41 x chart22Val1025=evalR 41 x chart22Val13*evalR 41 x chart22Val1026 :=
  secondIdealCheck_sound 41 x chart22Val1022 chart22Val1025 chart22Val13 chart22Val1026 chart22Edge8_checked
theorem chart22Edge9_checked : secondIdealCheck 41 chart22Val210 chart22Val210 chart22Val484 chart22Val12=true := by decide +kernel
theorem chart22Edge9_sound (x:ℕ→A) : evalR 41 x chart22Val210-evalR 41 x chart22Val210=evalR 41 x chart22Val484*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val210 chart22Val210 chart22Val484 chart22Val12 chart22Edge9_checked
theorem chart22Edge10_checked : secondIdealCheck 41 chart22Val802 chart22Val802 chart22Val484 chart22Val12=true := by decide +kernel
theorem chart22Edge10_sound (x:ℕ→A) : evalR 41 x chart22Val802-evalR 41 x chart22Val802=evalR 41 x chart22Val484*evalR 41 x chart22Val12 :=
  secondIdealCheck_sound 41 x chart22Val802 chart22Val802 chart22Val484 chart22Val12 chart22Edge10_checked
theorem chart22Edge11_checked : secondIdealCheck 41 chart22Val1019 chart22Val1027 chart22Val484 chart22Val803=true := by decide +kernel
theorem chart22Edge11_sound (x:ℕ→A) : evalR 41 x chart22Val1019-evalR 41 x chart22Val1027=evalR 41 x chart22Val484*evalR 41 x chart22Val803 :=
  secondIdealCheck_sound 41 x chart22Val1019 chart22Val1027 chart22Val484 chart22Val803 chart22Edge11_checked
#print axioms chart22Edge0_sound
end
end MF25.ReflectionSixthPacket.RatJet
