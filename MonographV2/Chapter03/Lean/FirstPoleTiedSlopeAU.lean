import FirstPoleTiedPoleRel
import FirstPoleTiedFix

/-! The two compensated affine rows. Only the entries fixed by the chart are specialized. -/
namespace MultiplicationBudget.BReflection.Balanced.Away
noncomputable section
set_option maxRecDepth 80000
set_option maxHeartbeats 12000000
open Sparse

def M9 : IP := [(16777216,81)]
def X9 : IP := [(68,-19170),(193,17820),(4162,30780),(8256,-4860),(262209,-1080),(16777218,-1215),(16781312,405),(1073741890,12960),(1073745984,-3240),(1090519040,135),(2147483712,-648)]
def B9 : IP := [(65,972)]
def D9 : IP := [(2,486),(4096,-324),(1073741824,-81)]
def M10 : IP := [(67,8100),(192,-1620),(4161,-9720),(262208,243),(16777217,243)]
def X10 : IP := [(69,-58320),(194,-93150),(4163,-6480),(4288,24300),(8257,29160),(262210,4455),(266304,-2025),(16777219,-945),(16777344,-1620),(16781313,-2025),(17039360,108),(1073741891,10800),(1073742016,8100),(1073745985,16200),(1074004032,-675),(1090519041,-675),(2147483713,3240),(68719476801,6480),(4398046511169,-4860)]
def B10 : IP := [(66,-1620),(4160,1620),(16777216,-108),(1073741888,405)]
def D10 : IP := [(3,-540),(128,810),(4097,1620),(262144,-108),(1073741825,405)]
def eraseC : Fix := ⟨[],[8,11,12]⟩
def matchPrefix : Fix := ⟨[1,3,5,9,10],[0,8,11,12]⟩

variable {K : Type} [CommRing K]

def sample (w : Fin 11 → K) (q : IP) := read (vec 1 1 w) q

theorem sample_map {F : Type} [CommRing F] (φ : K →+* F) (w : Fin 11 → K) (q : IP) :
    φ (sample w q) = sample (φ ∘ w) q := by
  rw [sample,read_map,vec_map,map_one,sample]

theorem eraseC_valid (w : Fin 11 → K) (h : w 8=1) : eraseC.valid (vec 1 1 w) := by
  constructor
  · simp [eraseC]
  intro i hi
  simp only [eraseC,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl
  · exact h
  · rfl
  · rfl

theorem match_valid (w : Fin 11 → K) (a : w 0=1) (b : w 1=0) (f : w 3=0)
    (x : w 5=0) (h : w 8=1) (s : w 9=0) (r : w 10=0) : matchPrefix.valid (vec 1 1 w) := by
  constructor
  · intro i hi
    simp only [matchPrefix,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl
    · exact b
    · exact f
    · exact x
    · exact s
    · exact r
  intro i hi
  simp only [matchPrefix,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact a
  · exact h
  · rfl
  · rfl

#print axioms sample_map
#print axioms eraseC_valid
#print axioms match_valid

theorem read_unit (w : Fin 11 → K) : read (vec 1 1 w) [(0,1)]=1 := by
  change ((1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_unit

theorem read_du (w : Fin 11 → K) : read (vec 1 1 w) [(68719476736,2),(4398046511104,-1)]=2*w 6 + (-1)*w 7 := by
  change ((2:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^1*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1))))))))))))))))+ (((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^1*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0)=_
  push_cast
  ring
#print axioms read_du

theorem read_dx (w : Fin 11 → K) : read (vec 1 1 w) [(1073741824,-1)]=(-1)*w 5 := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^1*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_dx

theorem read_ds (w : Fin 11 → K) : read (vec 1 1 w) [(18014398509481984,-1)]=(-1)*w 9 := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^1*(w 10^0*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_ds

theorem read_dr (w : Fin 11 → K) : read (vec 1 1 w) [(1152921504606846976,-1)]=(-1)*w 10 := by
  change ((-1:ℤ):K)*(w 0^0*(w 1^0*(w 2^0*(w 3^0*(w 4^0*(w 5^0*(w 6^0*(w 7^0*(w 8^0*(w 9^0*(w 10^1*((1:K)^0*((1:K)^0*((0:K)^0*((0:K)^0*(1)))))))))))))))) + 0=_
  push_cast
  ring
#print axioms read_dr
end
end MultiplicationBudget.BReflection.Balanced.Away
