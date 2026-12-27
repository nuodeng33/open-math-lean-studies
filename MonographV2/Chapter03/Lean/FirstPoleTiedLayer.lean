import FirstPoleTiedScaling

/-! Separate the two independent affine variables. Multiplying by their denominators commutes with the two graded substitutions. -/
namespace MultiplicationBudget.BReflection.Balanced
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 6400000


def uDeg (j : Fin 11) : ℕ := if uUse j then 1 else 0
def cDeg (j : Fin 11) : ℕ := if cUse j then 1 else 0

def clearVec {K : Type*} [CommRing K] (U C : K) (z : Fin 11 → K) : Fin 11 → K :=
  ![z 0,z 1,z 2,z 3,z 4,z 5,z 6,U*z 7,C*z 8,z 9,z 10]

def clearedTerm {K : Type*} [CommRing K] (j : Fin 11) (R S U C : K) (z : Fin 11 → K)
    (t : Term) : K :=
  U^(uDeg j-t.e 7)*C^(cDeg j-t.e 8)*liftTerm R S z t

def clearedRow {K : Type*} [CommRing K] (R S U C : K) (z : Fin 11 → K) (j : Fin 11) :=
  ((terms j).map (clearedTerm j R S U C z)).sum

variable {K : Type*} [CommRing K]

theorem clear_value (U C : K) (z : Fin 11 → K) (t : Term) :
    termEval (clearVec U C z) t=U^(t.e 7)*C^(t.e 8)*termEval z t := by
  rw [termEval_explicit,termEval_explicit]
  change (t.c:K)*z 0^(t.e 0)*z 1^(t.e 1)*z 2^(t.e 2)*z 3^(t.e 3)*z 4^(t.e 4)*
    z 5^(t.e 5)*z 6^(t.e 6)*(U*z 7)^(t.e 7)*(C*z 8)^(t.e 8)*z 9^(t.e 9)*z 10^(t.e 10)=_
  simp only [mul_pow]
  ring

theorem clear_term (R S U C : K) (z : Fin 11 → K) (j : Fin 11) (t : Term)
    (h : t∈terms j) :
    clearedTerm j R S U C (clearVec U C z) t=U^(uDeg j)*C^(cDeg j)*liftTerm R S z t := by
  obtain ⟨_,_,_,hu,hc⟩ := terms_valid j t h
  have a : U^(uDeg j-t.e 7)*U^(t.e 7)=U^(uDeg j) := by
    rw [←pow_add,Nat.sub_add_cancel (show t.e 7≤uDeg j from hu)]
  have b : C^(cDeg j-t.e 8)*C^(t.e 8)=C^(cDeg j) := by
    rw [←pow_add,Nat.sub_add_cancel (show t.e 8≤cDeg j from hc)]
  rw [clearedTerm,liftTerm,liftTerm,clear_value,←a,←b]
  ring

theorem clear_eq (R S U C : K) (z : Fin 11 → K) (j : Fin 11) :
    clearedRow R S U C (clearVec U C z) j=U^(uDeg j)*C^(cDeg j)*liftRow R S z j := by
  unfold clearedRow liftRow
  rw [←List.sum_map_mul_left]
  congr 1
  exact List.map_congr_left (clear_term R S U C z j)

theorem clearedTerm_map {L : Type*} [CommRing L] (φ : K →+* L)
    (j : Fin 11) (R S U C : K) (z : Fin 11 → K) (t : Term) :
    φ (clearedTerm j R S U C z t)=clearedTerm j (φ R) (φ S) (φ U) (φ C) (φ ∘ z) t := by
  simp only [clearedTerm,map_mul,map_pow,liftTerm_map]

theorem clearedRow_map {L : Type*} [CommRing L] (φ : K →+* L)
    (R S U C : K) (z : Fin 11 → K) (j : Fin 11) :
    φ (clearedRow R S U C z j)=clearedRow (φ R) (φ S) (φ U) (φ C) (φ ∘ z) j := by
  simp only [clearedRow,map_list_sum,List.map_map,Function.comp_def,clearedTerm_map]

def bit {A : Type*} [Zero A] [One A] (b : Bool) : A := if b then 0 else 1
structure Mode where
  h : Bool
  s : Bool
  u : Bool
  c : Bool

def keep (m : Mode) (j : Fin 11) (t : Term) : Bool :=
  (!m.h || decide (powerH t.e=0)) && (!m.s || decide (powerS t.e=0)) &&
    (!m.u || decide (uDeg j-t.e 7=0)) && (!m.c || decide (cDeg j-t.e 8=0))
def face (m : Mode) (j : Fin 11) := (terms j).filter (keep m j)

theorem bit_pow (b : Bool) (n : ℕ) :
    (bit b:K)^n=if (!b || decide (n=0)) then 1 else 0 := by
  cases b
  · simp [bit]
  by_cases hn : n=0
  · simp [hn]
  simp [bit,hn,zero_pow hn]

theorem face_term (m : Mode) (j : Fin 11) (z : Fin 11 → K) (t : Term) :
    clearedTerm j (bit m.h) (bit m.s) (bit m.u) (bit m.c) z t=
      if keep m j t then termEval z t else 0 := by
  simp only [clearedTerm,liftTerm,bit_pow,keep,Bool.and_eq_true]
  split_ifs <;> simp_all

theorem face_eq (m : Mode) (z : Fin 11 → K) (j : Fin 11) :
    evalTerms (face m j) z=clearedRow (bit m.h) (bit m.s) (bit m.u) (bit m.c) z j := by
  have f (ts : List Term) :
      ((ts.filter (keep m j)).map (termEval z)).sum=
        (ts.map (clearedTerm j (bit m.h) (bit m.s) (bit m.u) (bit m.c) z)).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons,List.sum_cons,face_term]
      cases h : keep m j t <;> simp [h,ih]
  exact f (terms j)

#print axioms clear_term
#print axioms clear_eq
#print axioms clearedTerm_map
#print axioms clearedRow_map
#print axioms face_term
#print axioms face_eq
end
end MultiplicationBudget.BReflection.Balanced
