import FirstPoleTiedSlopeAU

/-! Residues of the slopes, the fourth intercept and the two columns used in the determinant. -/
namespace MultiplicationBudget.BReflection.Balanced.Away
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 23000000
open Sparse
variable {K : Type} [CommRing K]

theorem read_I4 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,90),(16781312,-324),(16785408,-2700),(16789504,1080),(50331648,-3)]=90*w 4 + (-324)*w 2*w 4 + (-2700)*w 2^2*w 4 + 1080*w 2^3*w 4 + (-3)*w 4^3 := by
  change ((90:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-324:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-2700:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((1080:ℤ):K)*(w 0^0*(w 1^0*(w 2^3*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-3:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^3*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms read_I4

theorem projI4 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    fragment 1 1 w 0 4=
      90*w 4 + (-324)*w 2*w 4 + (-2700)*w 2^2*w 4 + 1080*w 2^3*w 4 + (-3)*w 4^3 := by
  have h : matchPrefix.result (listOf 0 4)=[(16777216,90),(16781312,-324),(16785408,-2700),(16789504,1080),(50331648,-3)] := by decide +kernel
  rw [←read_piece,Fix.prove e h,read_I4]

#print axioms projI4

theorem read_S8 (w : Fin 11 → K) : read (vec 1 1 w) [(0,270),(4096,-972),(8192,-8100),(12288,3240),(33554432,-27)]=270 + (-972)*w 2 + (-8100)*w 2^2 + 3240*w 2^3 + (-27)*w 4^2 := by
  change ((270:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-972:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-8100:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((3240:ℤ):K)*(w 0^0*(w 1^0*(w 2^3*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-27:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^2*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))))=_
  push_cast
  ring
#print axioms read_S8

theorem projS8 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    fragment 1 1 w 1 8=
      270 + (-972)*w 2 + (-8100)*w 2^2 + 3240*w 2^3 + (-27)*w 4^2 := by
  have h : matchPrefix.result (listOf 1 8)=[(0,270),(4096,-972),(8192,-8100),(12288,3240),(33554432,-27)] := by decide +kernel
  rw [←read_piece,Fix.prove e h,read_S8]

#print axioms projS8

theorem read_S9 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,108),(16781312,486),(16785408,-162),(68736253952,-162)]=108*w 4 + 486*w 2*w 4 + (-162)*w 2^2*w 4 + (-162)*w 4*w 6 := by
  change ((108:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((486:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-162:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-162:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)))=_
  push_cast
  ring
#print axioms read_S9

theorem projS9 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    fragment 1 1 w 1 9=
      108*w 4 + 486*w 2*w 4 + (-162)*w 2^2*w 4 + (-162)*w 4*w 6 := by
  have h : matchPrefix.result (listOf 1 9)=[(16777216,108),(16781312,486),(16785408,-162),(68736253952,-162)] := by decide +kernel
  rw [←read_piece,Fix.prove e h,read_S9]

#print axioms projS9

theorem read_S10 (w : Fin 11 → K) : read (vec 1 1 w) [(16781312,-3942),(16785408,2754),(68736253952,-486)]=(-3942)*w 2*w 4 + 2754*w 2^2*w 4 + (-486)*w 4*w 6 := by
  change ((-3942:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((2754:ℤ):K)*(w 0^0*(w 1^0*(w 2^2*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-486:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0))=_
  push_cast
  ring
#print axioms read_S10

theorem projS10 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    fragment 1 1 w 1 10=
      (-3942)*w 2*w 4 + 2754*w 2^2*w 4 + (-486)*w 4*w 6 := by
  have h : matchPrefix.result (listOf 1 10)=[(16781312,-3942),(16785408,2754),(68736253952,-486)] := by decide +kernel
  rw [←read_piece,Fix.prove e h,read_S10]

#print axioms projS10

theorem read_M9 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,81)]=81*w 4 := by
  change ((81:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_M9

theorem projM9 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    sample w M9=
      81*w 4 := by
  have h : matchPrefix.result M9=[(16777216,81)] := by decide +kernel
  rw [sample,Fix.prove e h,read_M9]

#print axioms projM9

theorem read_M10 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,243)]=243*w 4 := by
  change ((243:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_M10

theorem projM10 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    sample w M10=
      243*w 4 := by
  have h : matchPrefix.result M10=[(16777216,243)] := by decide +kernel
  rw [sample,Fix.prove e h,read_M10]

#print axioms projM10

theorem read_X9 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,-1215),(16781312,405)]=(-1215)*w 4 + 405*w 2*w 4 := by
  change ((-1215:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((405:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_X9

theorem projX9 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    sample w X9=
      (-1215)*w 4 + 405*w 2*w 4 := by
  have h : matchPrefix.result X9=[(16777216,-1215),(16781312,405)] := by decide +kernel
  rw [sample,Fix.prove e h,read_X9]

#print axioms projX9

theorem read_X10 (w : Fin 11 → K) : read (vec 1 1 w) [(16777216,-945),(16781312,-2025)]=(-945)*w 4 + (-2025)*w 2*w 4 := by
  change ((-945:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-2025:ℤ):K)*(w 0^0*(w 1^0*(w 2^1*(w 3^0*(w 4^1*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_X10

theorem projX10 (w : Fin 11 → K) (e : matchPrefix.valid (vec 1 1 w)) :
    sample w X10=
      (-945)*w 4 + (-2025)*w 2*w 4 := by
  have h : matchPrefix.result X10=[(16777216,-945),(16781312,-2025)] := by decide +kernel
  rw [sample,Fix.prove e h,read_X10]

#print axioms projX10
end
end MultiplicationBudget.BReflection.Balanced.Away
