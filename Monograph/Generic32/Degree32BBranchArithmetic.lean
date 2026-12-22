module

public import MatrixCertificates.MultiplicationRank32Model

@[expose] public section

namespace MultiplicationBudget.TwoRationalBranches
open Chart
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option Elab.async false

def circuit {K : Type*} [Add K] [Mul K] (z : Fin 31 → K) (pw : ℕ → K) : K :=
  let c := pw 8+z 0*pw 6+z 1*pw 5+z 2*pw 3+(z 5+z 6*pw 1+z 7*pw 2+z 8*pw 4)
  let d := pw 12+(z 0+z 3)*pw 10+(z 1+z 4)*pw 9+z 9*pw 8+
    (z 2+z 0*z 4+z 1*z 3)*pw 7+z 10*pw 6+z 11*pw 5+z 13*pw 3+
    (z 16+z 15*pw 1+z 14*pw 2+z 12*pw 4)
  c*(d*d)+(z 17*(d*(c*c))+(z 18*(d*(c*pw 4))+(z 19*(d*(c*pw 2))+
    (z 20*(d*(c*pw 1))+(z 21*(d*c)+(z 22*(d*pw 4)+(z 23*(d*pw 2)+
    (z 24*(d*pw 1)+(z 25*d+(z 26*c+(z 27*pw 4+(z 28*pw 2+(z 29*pw 1+z 30)))))))))))))

theorem circuit_map {K L : Type*} [Add K] [Mul K] [Add L] [Mul L]
    (φ : K → L) (add : ∀ a b, φ (a+b)=φ a+φ b) (mul : ∀ a b, φ (a*b)=φ a*φ b)
    (z : Fin 31 → K) (pw : ℕ → K) :
    φ (circuit z pw) = circuit (φ ∘ z) (φ ∘ pw) := by
  simp only [circuit,add,mul,Function.comp_apply]

def pt0 : Fin 31 → ℤ := ![-2,3,0,-2,0,2,-1,1,-2,0,-2,0,2,-1,-2,0,3,1,-1,1,-1,-2,0,0,0,0,-3,-1,-2,-2,0]

def pt1 : Fin 31 → ℤ := ![-2,3,0,-2,0,2,-1,1,-2,1,-4,3,-1,-1,0,-2,3,-1,1,-1,1,2,0,0,0,0,-3,-1,-2,-2,0]

def point (side : Bool) : Fin 31 → ℤ := if side then pt1 else pt0
def jac (side : Bool) (K : Type*) [Ring K] : Matrix (Fin 31) (Fin 31) K :=
  fun i j => (circuit (fun k => (⟨(point side k : K),if k=j then 1 else 0⟩ : Jet K))
    (fun n => ⟨(i.val : K)^n,0⟩)).slope

theorem jac_map (side : Bool) {K L : Type*} [Ring K] [Ring L] (φ : K →+* L) :
    φ.mapMatrix (jac side K) = jac side L := by
  ext i j
  let z := fun k => (⟨(point side k : K),if k=j then 1 else 0⟩ : Jet K)
  let pw := fun n => (⟨(i.val : K)^n,0⟩ : Jet K)
  have e := circuit_map (mapJet φ)
    (fun a b => Jet.mk.injEq .. |>.mpr ⟨map_add φ _ _,map_add φ _ _⟩)
    (fun a b => by
      apply Jet.mk.injEq .. |>.mpr
      exact ⟨map_mul φ _ _, by change φ (a.val*b.slope+a.slope*b.val)=_ ; simp [mapJet]⟩) z pw
  have hz : mapJet φ ∘ z = fun k => (⟨(point side k : L),if k=j then 1 else 0⟩ : Jet L) := by
    funext k; by_cases h : k=j <;> simp [mapJet,z,h,Function.comp_apply]
  have hp : mapJet φ ∘ pw = fun n => (⟨(i.val : L)^n,0⟩ : Jet L) := by
    funext n; simp [mapJet,pw,Function.comp_apply]
  rw [hz,hp] at e
  exact congrArg Jet.slope e

abbrev M := Matrix (Fin 31) (Fin 31) (ZMod 101)

namespace B0
private def A0 : Fin 31 → ZMod 101 := ![0,0,0,0,0,12,0,0,0,0,0,0,0,0,0,0,12,12,0,0,0,6,0,0,0,3,2,0,0,0,1]
private def A1 : Fin 31 → ZMod 101 := ![1,53,1,98,26,27,27,27,27,75,75,75,75,75,75,75,75,77,89,89,89,89,95,95,95,95,2,1,1,1,1]
private def A2 : Fin 31 → ZMod 101 := ![85,39,99,95,54,9,18,36,43,54,64,32,16,8,4,2,1,90,63,41,71,86,40,10,5,53,95,16,4,2,1]
private def A3 : Fin 31 → ZMod 101 := ![98,3,56,41,87,62,85,53,73,95,33,11,71,91,64,55,52,45,5,23,75,25,14,24,8,70,22,81,9,3,1]
private def A4 : Fin 31 → ZMod 101 := ![13,17,87,57,30,64,54,14,22,23,33,84,21,81,96,24,6,3,59,10,53,89,67,61,91,48,25,54,16,4,1]
private def A5 : Fin 31 → ZMod 101 := ![86,16,12,97,34,3,15,75,57,3,89,38,48,50,10,2,61,12,46,18,44,29,27,94,39,28,84,19,25,5,1]
private def A6 : Fin 31 → ZMod 101 := ![10,35,44,87,73,38,26,55,61,1,87,65,95,100,84,14,36,27,14,6,1,17,35,15,53,93,61,84,36,6,1]
private def A7 : Fin 31 → ZMod 101 := ![54,18,67,53,18,0,0,0,0,65,24,90,85,41,78,40,49,80,66,57,37,63,4,31,91,13,67,78,49,7,1]
private def A8 : Fin 31 → ZMod 101 := ![44,34,64,9,76,22,75,95,20,88,14,27,16,2,76,60,58,13,39,59,20,53,58,23,66,84,86,56,64,8,1]
private def A9 : Fin 31 → ZMod 101 := ![67,39,26,32,89,7,63,62,73,60,98,67,86,32,26,59,29,25,60,98,67,86,65,22,81,9,32,97,81,9,1]
private def A10 : Fin 31 → ZMod 101 := ![9,23,90,42,18,51,5,50,51,41,60,6,41,95,60,6,41,30,84,17,32,84,13,88,29,13,22,1,100,10,1]
private def A11 : Fin 31 → ZMod 101 := ![39,88,19,36,2,21,29,16,17,91,50,78,53,14,38,31,12,76,8,61,79,99,37,17,75,16,63,97,20,11,1]
private def A12 : Fin 31 → ZMod 101 := ![91,57,45,16,18,84,99,77,79,57,53,97,67,14,18,52,38,73,5,33,28,36,8,73,65,98,89,31,43,12,1]
private def A13 : Fin 31 → ZMod 101 := ![18,20,72,96,15,30,87,20,47,81,71,21,56,82,84,22,25,79,91,86,61,28,77,65,5,47,93,79,68,13,1]
private def A14 : Fin 31 → ZMod 101 := ![7,38,42,29,49,11,53,35,93,91,69,41,39,10,44,32,60,85,76,21,52,47,4,33,24,45,19,36,95,14,1]
private def A15 : Fin 31 → ZMod 101 := ![99,31,24,57,67,10,49,28,38,19,14,75,5,34,9,41,97,94,15,27,22,89,69,3,81,66,9,24,23,15,1]
private def A16 : Fin 31 → ZMod 101 := ![28,52,51,20,57,85,47,45,6,2,15,83,62,67,61,48,3,90,69,63,86,18,34,53,98,44,5,88,54,16,1]
private def A17 : Fin 31 → ZMod 101 := ![20,77,78,48,60,84,14,36,1,12,28,67,99,89,29,73,34,77,15,35,8,48,71,31,85,5,50,95,87,17,1]
private def A18 : Fin 31 → ZMod 101 := ![40,72,14,73,89,62,5,90,72,79,23,63,54,3,17,29,97,45,28,35,30,69,16,20,46,25,27,37,21,18,1]
private def A19 : Fin 31 → ZMod 101 := ![77,66,70,37,25,57,73,74,50,68,36,71,25,97,37,87,79,34,83,38,2,32,90,12,91,42,20,31,58,19,1]
private def A20 : Fin 31 → ZMod 101 := ![75,64,18,85,4,57,29,75,3,54,37,17,16,21,97,20,1,11,67,59,8,61,41,15,26,72,78,16,97,20,1]
private def A21 : Fin 31 → ZMod 101 := ![34,1,38,25,95,98,38,91,34,57,7,34,93,91,38,98,72,51,14,85,81,76,7,93,91,38,2,56,37,21,1]
private def A22 : Fin 31 → ZMod 101 := ![45,3,95,1,50,9,97,13,30,40,51,62,12,74,86,59,44,23,29,90,50,39,36,56,76,31,99,37,80,22,1]
private def A23 : Fin 31 → ZMod 101 := ![34,6,48,67,82,49,16,65,45,49,82,87,96,92,4,88,17,66,35,73,91,83,18,26,67,60,30,71,24,23,1]
private def A24 : Fin 31 → ZMod 101 := ![63,6,34,80,54,90,39,27,99,10,67,7,55,57,15,89,50,65,70,65,49,82,65,82,96,4,71,92,71,24,1]
private def A25 : Fin 31 → ZMod 101 := ![5,96,84,51,24,2,50,38,15,65,30,82,76,100,4,85,64,77,47,45,22,13,4,64,47,14,37,58,19,25,1]
private def A26 : Fin 31 → ZMod 101 := ![34,55,17,60,8,53,65,74,29,9,16,55,6,8,78,3,4,70,29,74,65,53,84,82,42,56,28,52,70,26,1]
private def A27 : Fin 31 → ZMod 101 := ![12,59,100,11,99,43,50,37,6,68,49,28,16,38,65,66,81,85,56,76,29,31,43,80,89,22,6,80,22,27,1]
private def A28 : Fin 31 → ZMod 101 := ![37,58,53,81,19,84,29,4,5,65,52,74,82,39,5,11,4,74,10,8,58,67,50,40,88,32,81,71,77,28,1]
private def A29 : Fin 31 → ZMod 101 := ![55,48,79,59,22,56,8,30,81,89,18,25,74,13,91,31,15,67,16,77,34,36,90,67,65,51,72,79,33,29,1]
private def A30 : Fin 31 → ZMod 101 := ![29,30,7,43,57,46,67,91,90,19,54,22,95,20,68,9,71,11,56,5,17,78,39,63,93,94,61,81,92,30,1]
private def A : M := ![A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11,A12,A13,A14,A15,A16,A17,A18,A19,A20,A21,A22,A23,A24,A25,A26,A27,A28,A29,A30]
private def I0 : Fin 31 → ZMod 101 := ![64,98,23,23,25,25,63,85,37,66,0,43,3,39,98,97,1,57,87,49,92,68,61,92,66,53,9,37,23,50,82]
private def I1 : Fin 31 → ZMod 101 := ![41,57,53,90,42,14,97,50,92,53,38,74,10,52,28,19,46,3,31,36,66,95,13,61,8,83,57,27,77,91,11]
private def I2 : Fin 31 → ZMod 101 := ![58,57,89,31,40,1,27,67,32,97,81,14,67,29,22,68,70,29,59,13,64,87,54,51,75,8,56,33,19,83,34]
private def I3 : Fin 31 → ZMod 101 := ![48,78,36,65,61,26,87,51,31,15,3,54,73,9,56,79,50,83,48,45,67,12,96,91,32,85,85,44,36,49,21]
private def I4 : Fin 31 → ZMod 101 := ![93,100,3,53,29,59,73,83,75,2,93,24,76,15,12,98,88,5,55,19,81,95,41,44,90,64,2,61,83,87,14]
private def I5 : Fin 31 → ZMod 101 := ![14,86,25,17,32,89,18,36,37,38,86,98,61,37,87,33,17,27,72,35,69,54,14,61,21,29,22,32,35,35,97]
private def I6 : Fin 31 → ZMod 101 := ![97,7,59,11,74,91,39,64,80,45,56,88,63,9,38,12,22,27,72,69,30,1,97,42,5,1,68,69,12,93,74]
private def I7 : Fin 31 → ZMod 101 := ![46,8,64,12,59,67,6,24,39,58,48,90,99,44,53,88,25,42,62,17,70,81,34,26,47,7,17,34,67,4,76]
private def I8 : Fin 31 → ZMod 101 := ![22,21,38,51,33,5,12,2,76,38,5,29,45,35,82,79,11,67,5,96,26,1,33,39,63,100,24,7,6,55,5]
private def I9 : Fin 31 → ZMod 101 := ![4,17,46,3,2,27,48,23,0,79,74,67,17,66,79,92,82,8,59,84,67,7,99,9,0,45,12,81,82,53,82]
private def I10 : Fin 31 → ZMod 101 := ![7,46,79,31,42,13,79,32,29,35,24,15,13,62,90,15,60,84,33,95,21,35,60,1,99,35,72,82,62,49,14]
private def I11 : Fin 31 → ZMod 101 := ![31,32,24,60,87,75,61,30,15,15,100,69,49,38,24,99,23,32,52,26,64,17,21,36,65,89,18,6,52,31,73]
private def I12 : Fin 31 → ZMod 101 := ![40,8,17,29,0,0,32,30,33,14,65,16,84,41,11,20,6,37,4,20,6,24,19,42,27,66,61,42,17,9,89]
private def I13 : Fin 31 → ZMod 101 := ![38,71,64,10,91,51,92,35,2,65,47,75,46,9,41,48,34,96,65,15,45,19,46,32,85,56,93,79,5,95,66]
private def I14 : Fin 31 → ZMod 101 := ![93,86,42,5,98,5,54,58,78,11,32,50,75,97,33,41,59,40,31,12,45,97,79,83,99,79,29,97,21,51,37]
private def I15 : Fin 31 → ZMod 101 := ![94,50,10,50,89,33,37,81,58,16,54,94,81,20,40,90,22,35,23,91,53,10,86,50,87,83,30,2,35,60,52]
private def I16 : Fin 31 → ZMod 101 := ![43,95,69,59,88,58,5,33,6,81,71,30,4,100,52,95,88,99,66,14,24,25,100,32,48,42,23,90,32,40,4]
private def I17 : Fin 31 → ZMod 101 := ![88,4,37,4,5,34,54,47,20,40,23,21,26,96,89,19,38,40,4,39,57,47,76,33,56,100,39,31,77,72,98]
private def I18 : Fin 31 → ZMod 101 := ![59,4,81,100,6,81,28,56,75,83,53,77,2,7,94,96,11,75,0,90,78,95,69,70,60,86,99,19,32,46,86]
private def I19 : Fin 31 → ZMod 101 := ![40,93,58,95,100,54,48,7,8,10,80,98,90,100,98,68,97,9,31,83,87,100,35,20,73,2,89,76,51,0,18]
private def I20 : Fin 31 → ZMod 101 := ![23,70,66,19,57,12,54,33,31,55,57,95,59,23,47,32,53,1,28,16,83,36,23,11,94,46,52,42,59,89,48]
private def I21 : Fin 31 → ZMod 101 := ![27,3,8,56,46,62,13,96,96,45,74,1,63,45,0,62,39,52,89,36,6,37,79,95,14,60,88,69,54,95,5]
private def I22 : Fin 31 → ZMod 101 := ![35,26,79,96,36,21,9,25,5,5,61,73,71,64,29,73,59,15,49,92,81,98,92,96,50,38,53,86,53,28,18]
private def I23 : Fin 31 → ZMod 101 := ![8,16,34,4,35,7,97,65,80,52,51,40,96,90,80,10,67,89,61,67,16,53,37,56,89,19,5,38,7,57,89]
private def I24 : Fin 31 → ZMod 101 := ![54,9,74,57,50,17,13,63,19,11,57,58,53,21,44,4,18,68,43,62,31,23,94,63,86,64,77,20,70,60,31]
private def I25 : Fin 31 → ZMod 101 := ![87,69,26,32,17,19,15,16,34,64,69,41,51,43,98,0,37,10,22,73,31,32,99,99,57,96,84,55,54,59,26]
private def I26 : Fin 31 → ZMod 101 := ![19,6,66,71,21,26,17,32,46,85,88,96,51,71,89,78,50,8,66,63,22,43,46,2,49,42,51,29,89,20,73]
private def I27 : Fin 31 → ZMod 101 := ![93,5,4,54,9,18,65,30,65,71,41,69,98,86,88,45,45,67,45,86,72,46,3,57,35,100,29,65,26,15,84]
private def I28 : Fin 31 → ZMod 101 := ![4,43,16,43,99,50,37,50,81,78,59,8,0,39,28,72,8,50,88,48,9,59,11,69,57,74,93,80,48,67,47]
private def I29 : Fin 31 → ZMod 101 := ![0,80,38,87,92,86,12,81,18,27,31,59,82,45,75,89,65,68,30,74,97,46,78,50,28,41,19,23,28,49,18]
private def I30 : Fin 31 → ZMod 101 := ![22,68,89,82,50,74,30,41,90,86,43,12,93,97,24,31,61,74,89,100,47,3,89,41,66,44,29,52,32,75,85]
private def I : M := ![I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30]
private theorem j0 : ∀ j, jac false (ZMod 101) 0 j = A 0 j := by decide +kernel
private theorem c0 : ∀ j, (A*I) 0 j =(1:M) 0 j := by decide +kernel
private theorem j1 : ∀ j, jac false (ZMod 101) 1 j = A 1 j := by decide +kernel
private theorem c1 : ∀ j, (A*I) 1 j =(1:M) 1 j := by decide +kernel
private theorem j2 : ∀ j, jac false (ZMod 101) 2 j = A 2 j := by decide +kernel
private theorem c2 : ∀ j, (A*I) 2 j =(1:M) 2 j := by decide +kernel
private theorem j3 : ∀ j, jac false (ZMod 101) 3 j = A 3 j := by decide +kernel
private theorem c3 : ∀ j, (A*I) 3 j =(1:M) 3 j := by decide +kernel
private theorem j4 : ∀ j, jac false (ZMod 101) 4 j = A 4 j := by decide +kernel
private theorem c4 : ∀ j, (A*I) 4 j =(1:M) 4 j := by decide +kernel
private theorem j5 : ∀ j, jac false (ZMod 101) 5 j = A 5 j := by decide +kernel
private theorem c5 : ∀ j, (A*I) 5 j =(1:M) 5 j := by decide +kernel
private theorem j6 : ∀ j, jac false (ZMod 101) 6 j = A 6 j := by decide +kernel
private theorem c6 : ∀ j, (A*I) 6 j =(1:M) 6 j := by decide +kernel
private theorem j7 : ∀ j, jac false (ZMod 101) 7 j = A 7 j := by decide +kernel
private theorem c7 : ∀ j, (A*I) 7 j =(1:M) 7 j := by decide +kernel
private theorem j8 : ∀ j, jac false (ZMod 101) 8 j = A 8 j := by decide +kernel
private theorem c8 : ∀ j, (A*I) 8 j =(1:M) 8 j := by decide +kernel
private theorem j9 : ∀ j, jac false (ZMod 101) 9 j = A 9 j := by decide +kernel
private theorem c9 : ∀ j, (A*I) 9 j =(1:M) 9 j := by decide +kernel
private theorem j10 : ∀ j, jac false (ZMod 101) 10 j = A 10 j := by decide +kernel
private theorem c10 : ∀ j, (A*I) 10 j =(1:M) 10 j := by decide +kernel
private theorem j11 : ∀ j, jac false (ZMod 101) 11 j = A 11 j := by decide +kernel
private theorem c11 : ∀ j, (A*I) 11 j =(1:M) 11 j := by decide +kernel
private theorem j12 : ∀ j, jac false (ZMod 101) 12 j = A 12 j := by decide +kernel
private theorem c12 : ∀ j, (A*I) 12 j =(1:M) 12 j := by decide +kernel
private theorem j13 : ∀ j, jac false (ZMod 101) 13 j = A 13 j := by decide +kernel
private theorem c13 : ∀ j, (A*I) 13 j =(1:M) 13 j := by decide +kernel
private theorem j14 : ∀ j, jac false (ZMod 101) 14 j = A 14 j := by decide +kernel
private theorem c14 : ∀ j, (A*I) 14 j =(1:M) 14 j := by decide +kernel
private theorem j15 : ∀ j, jac false (ZMod 101) 15 j = A 15 j := by decide +kernel
private theorem c15 : ∀ j, (A*I) 15 j =(1:M) 15 j := by decide +kernel
private theorem j16 : ∀ j, jac false (ZMod 101) 16 j = A 16 j := by decide +kernel
private theorem c16 : ∀ j, (A*I) 16 j =(1:M) 16 j := by decide +kernel
private theorem j17 : ∀ j, jac false (ZMod 101) 17 j = A 17 j := by decide +kernel
private theorem c17 : ∀ j, (A*I) 17 j =(1:M) 17 j := by decide +kernel
private theorem j18 : ∀ j, jac false (ZMod 101) 18 j = A 18 j := by decide +kernel
private theorem c18 : ∀ j, (A*I) 18 j =(1:M) 18 j := by decide +kernel
private theorem j19 : ∀ j, jac false (ZMod 101) 19 j = A 19 j := by decide +kernel
private theorem c19 : ∀ j, (A*I) 19 j =(1:M) 19 j := by decide +kernel
private theorem j20 : ∀ j, jac false (ZMod 101) 20 j = A 20 j := by decide +kernel
private theorem c20 : ∀ j, (A*I) 20 j =(1:M) 20 j := by decide +kernel
private theorem j21 : ∀ j, jac false (ZMod 101) 21 j = A 21 j := by decide +kernel
private theorem c21 : ∀ j, (A*I) 21 j =(1:M) 21 j := by decide +kernel
private theorem j22 : ∀ j, jac false (ZMod 101) 22 j = A 22 j := by decide +kernel
private theorem c22 : ∀ j, (A*I) 22 j =(1:M) 22 j := by decide +kernel
private theorem j23 : ∀ j, jac false (ZMod 101) 23 j = A 23 j := by decide +kernel
private theorem c23 : ∀ j, (A*I) 23 j =(1:M) 23 j := by decide +kernel
private theorem j24 : ∀ j, jac false (ZMod 101) 24 j = A 24 j := by decide +kernel
private theorem c24 : ∀ j, (A*I) 24 j =(1:M) 24 j := by decide +kernel
private theorem j25 : ∀ j, jac false (ZMod 101) 25 j = A 25 j := by decide +kernel
private theorem c25 : ∀ j, (A*I) 25 j =(1:M) 25 j := by decide +kernel
private theorem j26 : ∀ j, jac false (ZMod 101) 26 j = A 26 j := by decide +kernel
private theorem c26 : ∀ j, (A*I) 26 j =(1:M) 26 j := by decide +kernel
private theorem j27 : ∀ j, jac false (ZMod 101) 27 j = A 27 j := by decide +kernel
private theorem c27 : ∀ j, (A*I) 27 j =(1:M) 27 j := by decide +kernel
private theorem j28 : ∀ j, jac false (ZMod 101) 28 j = A 28 j := by decide +kernel
private theorem c28 : ∀ j, (A*I) 28 j =(1:M) 28 j := by decide +kernel
private theorem j29 : ∀ j, jac false (ZMod 101) 29 j = A 29 j := by decide +kernel
private theorem c29 : ∀ j, (A*I) 29 j =(1:M) 29 j := by decide +kernel
private theorem j30 : ∀ j, jac false (ZMod 101) 30 j = A 30 j := by decide +kernel
private theorem c30 : ∀ j, (A*I) 30 j =(1:M) 30 j := by decide +kernel
private theorem eqJ : jac false (ZMod 101) = A := by
  ext i j; fin_cases i
  · exact j0 j
  · exact j1 j
  · exact j2 j
  · exact j3 j
  · exact j4 j
  · exact j5 j
  · exact j6 j
  · exact j7 j
  · exact j8 j
  · exact j9 j
  · exact j10 j
  · exact j11 j
  · exact j12 j
  · exact j13 j
  · exact j14 j
  · exact j15 j
  · exact j16 j
  · exact j17 j
  · exact j18 j
  · exact j19 j
  · exact j20 j
  · exact j21 j
  · exact j22 j
  · exact j23 j
  · exact j24 j
  · exact j25 j
  · exact j26 j
  · exact j27 j
  · exact j28 j
  · exact j29 j
  · exact j30 j
private theorem eqI : A*I=1 := by
  ext i j; fin_cases i
  · exact c0 j
  · exact c1 j
  · exact c2 j
  · exact c3 j
  · exact c4 j
  · exact c5 j
  · exact c6 j
  · exact c7 j
  · exact c8 j
  · exact c9 j
  · exact c10 j
  · exact c11 j
  · exact c12 j
  · exact c13 j
  · exact c14 j
  · exact c15 j
  · exact c16 j
  · exact c17 j
  · exact c18 j
  · exact c19 j
  · exact c20 j
  · exact c21 j
  · exact c22 j
  · exact c23 j
  · exact c24 j
  · exact c25 j
  · exact c26 j
  · exact c27 j
  · exact c28 j
  · exact c29 j
  · exact c30 j
theorem unit : IsUnit (jac false (ZMod 101)).det := by
  rw [eqJ]
  refine isUnit_iff_exists_inv.mpr ⟨I.det, ?_⟩
  rw [← Matrix.det_mul,eqI,Matrix.det_one]
end B0

namespace B1
private def A0 : Fin 31 → ZMod 101 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,12,12,0,0,0,6,0,0,0,3,2,0,0,0,1]
private def A1 : Fin 31 → ZMod 101 := ![27,79,27,98,26,53,53,53,53,75,75,75,75,75,75,75,75,73,87,87,87,87,94,94,94,94,2,1,1,1,1]
private def A2 : Fin 31 → ZMod 101 := ![21,7,91,95,54,8,16,32,27,54,64,32,16,8,4,2,1,5,54,64,32,16,92,23,62,31,95,16,4,2,1]
private def A3 : Fin 31 → ZMod 101 := ![65,93,66,41,87,10,30,90,2,95,33,11,71,91,64,55,52,89,66,41,81,27,3,34,45,15,22,81,9,3,1]
private def A4 : Fin 31 → ZMod 101 := ![81,34,6,57,30,58,30,19,1,23,33,84,21,81,96,24,6,46,63,86,72,18,51,60,15,29,25,54,16,4,1]
private def A5 : Fin 31 → ZMod 101 := ![98,79,63,97,34,43,13,65,9,3,89,38,48,50,10,2,61,62,2,93,59,32,89,48,50,10,84,19,25,5,1]
private def A6 : Fin 31 → ZMod 101 := ![24,71,45,87,73,2,12,72,67,1,87,65,95,100,84,14,36,48,81,78,13,19,51,94,83,98,61,84,36,6,1]
private def A7 : Fin 31 → ZMod 101 := ![30,29,26,53,18,52,61,23,16,65,24,90,85,41,78,40,49,72,19,21,3,87,44,38,92,42,67,78,49,7,1]
private def A8 : Fin 31 → ZMod 101 := ![30,7,62,9,76,65,15,19,4,88,14,27,16,2,76,60,58,26,78,17,40,5,15,46,31,67,86,56,64,8,1]
private def A9 : Fin 31 → ZMod 101 := ![70,73,95,32,89,79,4,36,88,60,98,67,86,32,26,59,29,95,26,29,93,44,45,23,25,14,32,97,81,9,1]
private def A10 : Fin 31 → ZMod 101 := ![50,17,96,42,18,10,100,91,10,41,60,6,41,95,60,6,41,64,58,43,75,58,21,80,8,21,22,1,100,10,1]
private def A11 : Fin 31 → ZMod 101 := ![90,10,5,36,2,9,99,79,65,91,50,78,53,14,38,31,12,74,45,78,53,14,44,83,81,90,63,97,20,11,1]
private def A12 : Fin 31 → ZMod 101 := ![38,61,31,16,18,46,47,59,12,57,53,97,67,14,18,52,38,77,62,86,24,2,79,77,99,84,89,31,43,12,1]
private def A13 : Fin 31 → ZMod 101 := ![48,100,91,96,15,5,65,37,92,81,71,21,56,82,84,22,25,24,66,99,62,98,17,76,68,13,93,79,68,13,1]
private def A14 : Fin 31 → ZMod 101 := ![39,98,32,29,49,52,21,92,54,91,69,41,39,10,44,32,60,45,64,23,81,13,14,65,84,6,19,36,95,14,1]
private def A15 : Fin 31 → ZMod 101 := ![85,57,91,57,67,14,8,19,33,19,14,75,5,34,9,41,97,72,91,83,19,8,55,99,47,57,9,24,23,15,1]
private def A16 : Fin 31 → ZMod 101 := ![13,70,85,20,57,82,100,85,45,2,15,83,62,67,61,48,3,26,94,99,63,86,39,40,53,98,5,88,54,16,1]
private def A17 : Fin 31 → ZMod 101 := ![93,10,90,48,60,50,42,7,3,12,28,67,99,89,29,73,34,7,84,95,65,87,34,12,72,28,50,95,87,17,1]
private def A18 : Fin 31 → ZMod 101 := ![17,9,11,73,89,66,77,73,18,79,23,63,54,3,17,29,97,49,26,83,100,28,87,33,86,16,27,37,21,18,1]
private def A19 : Fin 31 → ZMod 101 := ![41,96,74,37,25,79,87,37,25,68,36,71,25,97,37,87,79,31,43,100,85,47,88,5,80,68,20,31,58,19,1]
private def A20 : Fin 31 → ZMod 101 := ![38,47,98,85,4,56,9,79,88,54,37,17,16,21,97,20,1,67,50,38,12,41,11,73,39,7,78,16,97,20,1]
private def A21 : Fin 31 → ZMod 101 := ![27,68,48,25,95,26,41,53,42,57,7,34,93,91,38,98,72,93,79,54,17,97,90,27,59,99,2,56,37,21,1]
private def A22 : Fin 31 → ZMod 101 := ![95,42,21,1,50,66,38,28,18,40,51,62,12,74,86,59,44,91,84,97,9,5,59,2,46,48,99,37,80,22,1]
private def A23 : Fin 31 → ZMod 101 := ![53,20,57,67,82,32,29,61,50,49,82,87,96,92,4,88,17,40,61,32,98,35,66,28,10,18,30,71,24,23,1]
private def A24 : Fin 31 → ZMod 101 := ![97,100,78,80,54,40,51,12,44,10,67,7,55,57,15,89,50,51,86,51,40,69,51,69,66,28,71,92,71,24,1]
private def A25 : Fin 31 → ZMod 101 := ![76,14,85,51,24,39,66,34,40,65,30,82,76,100,4,85,64,69,29,60,63,51,39,18,29,86,37,58,19,25,1]
private def A26 : Fin 31 → ZMod 101 := ![18,0,9,60,8,49,62,97,23,9,16,55,6,8,78,3,4,42,78,4,39,52,10,29,5,74,28,52,70,26,1]
private def A27 : Fin 31 → ZMod 101 := ![64,31,62,11,99,63,85,73,91,68,49,28,16,38,65,66,81,98,61,90,37,50,27,15,23,42,6,80,22,27,1]
private def A28 : Fin 31 → ZMod 101 := ![86,85,14,81,19,80,18,100,24,65,52,74,82,39,5,11,4,48,72,98,54,38,57,86,68,89,81,71,77,28,1]
private def A29 : Fin 31 → ZMod 101 := ![37,23,66,59,22,41,78,40,7,89,18,25,74,13,91,31,15,3,58,14,98,80,99,3,21,46,72,79,33,29,1]
private def A30 : Fin 31 → ZMod 101 := ![76,8,88,43,57,76,58,23,96,19,54,22,95,20,68,9,71,78,39,63,93,94,47,6,81,33,61,81,92,30,1]
private def A : M := ![A0,A1,A2,A3,A4,A5,A6,A7,A8,A9,A10,A11,A12,A13,A14,A15,A16,A17,A18,A19,A20,A21,A22,A23,A24,A25,A26,A27,A28,A29,A30]
private def I0 : Fin 31 → ZMod 101 := ![90,24,67,30,84,58,69,64,37,48,60,61,100,42,96,33,52,55,12,65,98,54,61,30,11,29,100,85,88,91,24]
private def I1 : Fin 31 → ZMod 101 := ![68,24,8,16,96,13,28,49,77,29,66,94,30,15,75,58,56,57,82,35,23,63,80,49,34,1,46,63,63,47,70]
private def I2 : Fin 31 → ZMod 101 := ![35,37,19,52,15,100,45,4,32,43,59,68,55,38,16,78,21,23,36,61,82,45,54,67,11,37,26,76,12,4,62]
private def I3 : Fin 31 → ZMod 101 := ![9,88,71,4,23,27,78,32,31,42,14,27,79,55,59,74,24,86,9,21,58,33,96,83,64,20,100,73,90,38,7]
private def I4 : Fin 31 → ZMod 101 := ![2,99,20,63,49,10,25,34,47,38,51,95,46,20,93,90,73,25,29,71,95,42,92,62,51,86,69,7,3,52,77]
private def I5 : Fin 31 → ZMod 101 := ![67,80,18,57,42,91,94,95,72,15,48,41,47,70,22,12,87,91,46,14,0,25,9,43,38,66,3,86,87,55,95]
private def I6 : Fin 31 → ZMod 101 := ![60,97,30,52,89,74,86,11,92,18,50,66,50,57,93,18,57,76,76,26,48,68,15,62,64,99,60,2,10,76,35]
private def I7 : Fin 31 → ZMod 101 := ![23,100,79,91,9,17,4,48,2,34,24,83,26,68,55,73,91,86,96,63,50,62,70,21,98,32,84,94,20,98,16]
private def I8 : Fin 31 → ZMod 101 := ![58,52,97,34,32,67,53,84,76,56,41,85,28,95,44,87,73,88,100,57,14,55,81,25,39,96,56,81,76,98,92]
private def I9 : Fin 31 → ZMod 101 := ![64,73,12,36,15,26,99,26,9,32,51,53,5,73,63,6,78,33,23,94,45,32,55,67,22,13,59,42,6,62,39]
private def I10 : Fin 31 → ZMod 101 := ![47,99,53,47,81,46,10,56,16,98,75,47,13,9,61,33,25,12,7,52,35,17,90,81,43,11,22,20,93,41,74]
private def I11 : Fin 31 → ZMod 101 := ![30,91,47,60,75,60,86,10,84,89,60,19,29,55,54,44,44,33,53,79,59,43,23,23,5,70,27,55,40,66,2]
private def I12 : Fin 31 → ZMod 101 := ![91,29,35,27,54,76,45,45,48,98,89,90,38,7,80,14,94,61,66,34,70,26,83,47,15,10,92,55,54,75,69]
private def I13 : Fin 31 → ZMod 101 := ![12,18,39,5,79,63,91,13,14,49,89,30,7,60,73,68,30,16,11,34,94,44,33,72,20,8,78,53,37,5,68]
private def I14 : Fin 31 → ZMod 101 := ![64,76,59,72,4,100,80,21,5,85,31,97,85,16,80,5,54,67,78,87,92,75,84,87,18,100,73,86,13,54,71]
private def I15 : Fin 31 → ZMod 101 := ![54,41,3,29,37,44,72,15,13,43,12,59,16,16,47,72,61,40,59,26,38,22,24,40,86,42,41,93,1,30,36]
private def I16 : Fin 31 → ZMod 101 := ![61,81,50,47,2,34,37,90,85,86,31,58,57,8,82,54,11,9,41,51,59,25,23,12,71,40,29,43,82,95,61]
private def I17 : Fin 31 → ZMod 101 := ![85,16,33,70,98,40,24,18,2,80,52,29,59,28,54,55,86,66,33,90,24,16,15,9,27,19,95,30,87,93,82]
private def I18 : Fin 31 → ZMod 101 := ![34,27,90,100,29,27,66,54,41,35,18,56,90,44,82,12,63,63,38,79,11,22,87,67,86,67,51,97,46,3,31]
private def I19 : Fin 31 → ZMod 101 := ![95,99,83,73,21,55,8,33,80,97,11,66,51,49,81,66,16,3,46,72,46,90,91,20,23,65,83,78,86,27,3]
private def I20 : Fin 31 → ZMod 101 := ![10,98,79,31,47,86,33,95,58,6,0,33,48,68,83,74,34,61,92,30,31,34,57,50,65,54,89,5,18,21,25]
private def I21 : Fin 31 → ZMod 101 := ![88,70,90,43,80,51,83,17,44,27,76,69,86,59,5,15,76,43,92,38,69,42,56,15,44,90,22,91,91,37,8]
private def I22 : Fin 31 → ZMod 101 := ![85,75,75,28,71,39,89,59,49,18,44,38,10,33,49,6,73,60,27,4,25,75,31,55,10,73,26,40,20,43,84]
private def I23 : Fin 31 → ZMod 101 := ![80,76,28,68,84,1,7,35,18,59,20,88,17,88,5,57,85,36,30,91,26,42,91,90,81,37,60,35,53,41,87]
private def I24 : Fin 31 → ZMod 101 := ![94,39,16,59,67,52,94,95,51,80,75,28,32,27,30,59,61,70,56,80,51,50,60,1,49,97,98,89,37,84,37]
private def I25 : Fin 31 → ZMod 101 := ![82,98,75,37,15,65,69,2,61,82,74,1,63,54,4,37,54,51,81,2,34,16,55,96,55,66,50,24,94,62,57]
private def I26 : Fin 31 → ZMod 101 := ![15,5,37,46,89,53,22,13,4,26,95,22,97,78,70,84,89,39,24,97,11,86,16,27,64,71,32,7,78,13,4]
private def I27 : Fin 31 → ZMod 101 := ![30,73,82,27,62,66,85,24,5,47,26,62,68,76,69,52,86,55,31,10,23,28,45,75,27,71,17,56,59,5,73]
private def I28 : Fin 31 → ZMod 101 := ![27,53,29,25,3,33,14,6,99,24,25,64,72,83,62,51,38,33,5,70,36,54,85,70,40,59,64,8,23,45,13]
private def I29 : Fin 31 → ZMod 101 := ![100,69,22,82,15,85,19,27,30,90,88,70,3,7,6,83,56,52,2,83,27,55,97,59,41,44,64,18,67,98,57]
private def I30 : Fin 31 → ZMod 101 := ![71,31,84,54,16,20,34,85,16,73,55,10,32,7,4,40,60,25,87,1,82,46,21,23,85,28,85,7,18,37,77]
private def I : M := ![I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,I13,I14,I15,I16,I17,I18,I19,I20,I21,I22,I23,I24,I25,I26,I27,I28,I29,I30]
private theorem j0 : ∀ j, jac true (ZMod 101) 0 j = A 0 j := by decide +kernel
private theorem c0 : ∀ j, (A*I) 0 j =(1:M) 0 j := by decide +kernel
private theorem j1 : ∀ j, jac true (ZMod 101) 1 j = A 1 j := by decide +kernel
private theorem c1 : ∀ j, (A*I) 1 j =(1:M) 1 j := by decide +kernel
private theorem j2 : ∀ j, jac true (ZMod 101) 2 j = A 2 j := by decide +kernel
private theorem c2 : ∀ j, (A*I) 2 j =(1:M) 2 j := by decide +kernel
private theorem j3 : ∀ j, jac true (ZMod 101) 3 j = A 3 j := by decide +kernel
private theorem c3 : ∀ j, (A*I) 3 j =(1:M) 3 j := by decide +kernel
private theorem j4 : ∀ j, jac true (ZMod 101) 4 j = A 4 j := by decide +kernel
private theorem c4 : ∀ j, (A*I) 4 j =(1:M) 4 j := by decide +kernel
private theorem j5 : ∀ j, jac true (ZMod 101) 5 j = A 5 j := by decide +kernel
private theorem c5 : ∀ j, (A*I) 5 j =(1:M) 5 j := by decide +kernel
private theorem j6 : ∀ j, jac true (ZMod 101) 6 j = A 6 j := by decide +kernel
private theorem c6 : ∀ j, (A*I) 6 j =(1:M) 6 j := by decide +kernel
private theorem j7 : ∀ j, jac true (ZMod 101) 7 j = A 7 j := by decide +kernel
private theorem c7 : ∀ j, (A*I) 7 j =(1:M) 7 j := by decide +kernel
private theorem j8 : ∀ j, jac true (ZMod 101) 8 j = A 8 j := by decide +kernel
private theorem c8 : ∀ j, (A*I) 8 j =(1:M) 8 j := by decide +kernel
private theorem j9 : ∀ j, jac true (ZMod 101) 9 j = A 9 j := by decide +kernel
private theorem c9 : ∀ j, (A*I) 9 j =(1:M) 9 j := by decide +kernel
private theorem j10 : ∀ j, jac true (ZMod 101) 10 j = A 10 j := by decide +kernel
private theorem c10 : ∀ j, (A*I) 10 j =(1:M) 10 j := by decide +kernel
private theorem j11 : ∀ j, jac true (ZMod 101) 11 j = A 11 j := by decide +kernel
private theorem c11 : ∀ j, (A*I) 11 j =(1:M) 11 j := by decide +kernel
private theorem j12 : ∀ j, jac true (ZMod 101) 12 j = A 12 j := by decide +kernel
private theorem c12 : ∀ j, (A*I) 12 j =(1:M) 12 j := by decide +kernel
private theorem j13 : ∀ j, jac true (ZMod 101) 13 j = A 13 j := by decide +kernel
private theorem c13 : ∀ j, (A*I) 13 j =(1:M) 13 j := by decide +kernel
private theorem j14 : ∀ j, jac true (ZMod 101) 14 j = A 14 j := by decide +kernel
private theorem c14 : ∀ j, (A*I) 14 j =(1:M) 14 j := by decide +kernel
private theorem j15 : ∀ j, jac true (ZMod 101) 15 j = A 15 j := by decide +kernel
private theorem c15 : ∀ j, (A*I) 15 j =(1:M) 15 j := by decide +kernel
private theorem j16 : ∀ j, jac true (ZMod 101) 16 j = A 16 j := by decide +kernel
private theorem c16 : ∀ j, (A*I) 16 j =(1:M) 16 j := by decide +kernel
private theorem j17 : ∀ j, jac true (ZMod 101) 17 j = A 17 j := by decide +kernel
private theorem c17 : ∀ j, (A*I) 17 j =(1:M) 17 j := by decide +kernel
private theorem j18 : ∀ j, jac true (ZMod 101) 18 j = A 18 j := by decide +kernel
private theorem c18 : ∀ j, (A*I) 18 j =(1:M) 18 j := by decide +kernel
private theorem j19 : ∀ j, jac true (ZMod 101) 19 j = A 19 j := by decide +kernel
private theorem c19 : ∀ j, (A*I) 19 j =(1:M) 19 j := by decide +kernel
private theorem j20 : ∀ j, jac true (ZMod 101) 20 j = A 20 j := by decide +kernel
private theorem c20 : ∀ j, (A*I) 20 j =(1:M) 20 j := by decide +kernel
private theorem j21 : ∀ j, jac true (ZMod 101) 21 j = A 21 j := by decide +kernel
private theorem c21 : ∀ j, (A*I) 21 j =(1:M) 21 j := by decide +kernel
private theorem j22 : ∀ j, jac true (ZMod 101) 22 j = A 22 j := by decide +kernel
private theorem c22 : ∀ j, (A*I) 22 j =(1:M) 22 j := by decide +kernel
private theorem j23 : ∀ j, jac true (ZMod 101) 23 j = A 23 j := by decide +kernel
private theorem c23 : ∀ j, (A*I) 23 j =(1:M) 23 j := by decide +kernel
private theorem j24 : ∀ j, jac true (ZMod 101) 24 j = A 24 j := by decide +kernel
private theorem c24 : ∀ j, (A*I) 24 j =(1:M) 24 j := by decide +kernel
private theorem j25 : ∀ j, jac true (ZMod 101) 25 j = A 25 j := by decide +kernel
private theorem c25 : ∀ j, (A*I) 25 j =(1:M) 25 j := by decide +kernel
private theorem j26 : ∀ j, jac true (ZMod 101) 26 j = A 26 j := by decide +kernel
private theorem c26 : ∀ j, (A*I) 26 j =(1:M) 26 j := by decide +kernel
private theorem j27 : ∀ j, jac true (ZMod 101) 27 j = A 27 j := by decide +kernel
private theorem c27 : ∀ j, (A*I) 27 j =(1:M) 27 j := by decide +kernel
private theorem j28 : ∀ j, jac true (ZMod 101) 28 j = A 28 j := by decide +kernel
private theorem c28 : ∀ j, (A*I) 28 j =(1:M) 28 j := by decide +kernel
private theorem j29 : ∀ j, jac true (ZMod 101) 29 j = A 29 j := by decide +kernel
private theorem c29 : ∀ j, (A*I) 29 j =(1:M) 29 j := by decide +kernel
private theorem j30 : ∀ j, jac true (ZMod 101) 30 j = A 30 j := by decide +kernel
private theorem c30 : ∀ j, (A*I) 30 j =(1:M) 30 j := by decide +kernel
private theorem eqJ : jac true (ZMod 101) = A := by
  ext i j; fin_cases i
  · exact j0 j
  · exact j1 j
  · exact j2 j
  · exact j3 j
  · exact j4 j
  · exact j5 j
  · exact j6 j
  · exact j7 j
  · exact j8 j
  · exact j9 j
  · exact j10 j
  · exact j11 j
  · exact j12 j
  · exact j13 j
  · exact j14 j
  · exact j15 j
  · exact j16 j
  · exact j17 j
  · exact j18 j
  · exact j19 j
  · exact j20 j
  · exact j21 j
  · exact j22 j
  · exact j23 j
  · exact j24 j
  · exact j25 j
  · exact j26 j
  · exact j27 j
  · exact j28 j
  · exact j29 j
  · exact j30 j
private theorem eqI : A*I=1 := by
  ext i j; fin_cases i
  · exact c0 j
  · exact c1 j
  · exact c2 j
  · exact c3 j
  · exact c4 j
  · exact c5 j
  · exact c6 j
  · exact c7 j
  · exact c8 j
  · exact c9 j
  · exact c10 j
  · exact c11 j
  · exact c12 j
  · exact c13 j
  · exact c14 j
  · exact c15 j
  · exact c16 j
  · exact c17 j
  · exact c18 j
  · exact c19 j
  · exact c20 j
  · exact c21 j
  · exact c22 j
  · exact c23 j
  · exact c24 j
  · exact c25 j
  · exact c26 j
  · exact c27 j
  · exact c28 j
  · exact c29 j
  · exact c30 j
theorem unit : IsUnit (jac true (ZMod 101)).det := by
  rw [eqJ]
  refine isUnit_iff_exists_inv.mpr ⟨I.det, ?_⟩
  rw [← Matrix.det_mul,eqI,Matrix.det_one]
end B1
end MultiplicationBudget.TwoRationalBranches
