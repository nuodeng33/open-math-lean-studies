import SecondPoleLinkPeakDirectionWeights
import SecondPoleLinkPeakDirectionLayer

/- Read the constant term and the affine coefficient of c independently.
The coefficients already include the common factor 2592. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 1500

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


def fixedC (p : List PowerTerm) := p.filter (fun m=>decide (m.c=0))
def slopeC (p : List PowerTerm) :=
  (p.filter (fun m=>decide (m.c=1))).map fun m=>{m with c:=0}

theorem affineC (j : Fin 11) : (powers j).all (fun m=>decide (m.c≤1))=true := by
  refine List.all_eq_true.mpr ?_
  intro m hm
  rw [powers] at hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  change decide (t.e 6 ≤ 1)=true
  apply decide_eq_true
  have b := (degrees j t ht).2.2.2
  exact b.trans (by split <;> decide)

theorem frontC (j : Fin 11) (h : j.val<4) : slopeC (powers j)=[] := by
  rw [slopeC,List.map_eq_nil_iff,List.filter_eq_nil_iff]
  intro m hm
  rw [powers] at hm
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  have b := (degrees j t ht).2.2.2
  have e : useC j=false := decide_eq_false (Nat.not_le.mpr h)
  rw [e] at b
  change t.e 6≤0 at b
  change ¬ decide (t.e 6=1)=true
  rw [decide_eq_true_eq]
  omega

section
variable {K F : Type} [CommRing K] [CommRing F]

theorem read_map (φ : K→+*F) (x : Fin 13→K) (p : List PowerTerm) :
    φ (readPoly x p)=readPoly (φ ∘ x) p := by
  simp only [readPoly,map_list_sum,List.map_map,Function.comp_def,upto_map]

theorem pack_map (φ : K→+*F) (a l : K) (z : Fin 11→K) :
    φ ∘ packed a l z=packed (φ a) (φ l) (φ ∘ z) := by
  funext i
  fin_cases i <;> rfl

def constantPart (a l : K) (z : Fin 11→K) (j : Fin 11) :=
  readPoly (packed a l z) (fixedC (powers j))
def coefficient (a l : K) (z : Fin 11→K) (j : Fin 11) :=
  readPoly (packed a l z) (slopeC (powers j))

theorem constant_map (φ : K→+*F) (a l : K) (z : Fin 11→K) (j : Fin 11) :
    φ (constantPart a l z j)=constantPart (φ a) (φ l) (φ ∘ z) j := by
  rw [constantPart,read_map,pack_map,constantPart]

theorem coefficient_map (φ : K→+*F) (a l : K) (z : Fin 11→K) (j : Fin 11) :
    φ (coefficient a l z j)=coefficient (φ a) (φ l) (φ ∘ z) j := by
  rw [coefficient,read_map,pack_map,coefficient]

theorem affine_read (x y : Fin 13→K) (h : ∀ i,i≠8 → x i=y i)
    (p : List PowerTerm) (le : p.all (fun m=>decide (m.c≤1))=true) :
    readPoly x p=readPoly y (fixedC p)+x 8*readPoly y (slopeC p) := by
  induction p with
  | nil => simp [readPoly,fixedC,slopeC]
  | cons m p ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at le
    have b : m.c≤1 := le.1
    specialize ih le.2
    have cut : m.c=0 ∨ m.c=1 := by omega
    have key : upto x m=x 8^m.c*upto y {m with c:=0} := by
      unfold upto
      rw [h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide),
        h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
        h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide)]
      dsimp only
      ring
    have cons (v : Fin 13→K) (a : PowerTerm) (q : List PowerTerm) :
        readPoly v (a::q)=upto v a+readPoly v q := by
      simp only [readPoly,List.map_cons,List.sum_cons]
    rw [cons,ih,key]
    rcases cut with e|e
    · have a : fixedC (m::p)=m::fixedC p := List.filter_cons_of_pos (p:=fun v : PowerTerm=>decide (v.c=0)) (a:=m) (l:=p) (decide_eq_true e)
      have b : slopeC (m::p)=slopeC p := by
        unfold slopeC
        rw [List.filter_cons_of_neg (p:=fun v : PowerTerm=>decide (v.c=1)) (a:=m) (by simp [e])]
      have c : {m with c:=0}=m := by rw [←e]
      rw [a,b,cons,c,e,pow_zero,one_mul,add_assoc]
    have a : fixedC (m::p)=fixedC p := by
      unfold fixedC
      rw [List.filter_cons_of_neg (p:=fun v : PowerTerm=>decide (v.c=0)) (a:=m) (by simp [e])]
    have b : slopeC (m::p)={m with c:=0}::slopeC p := by
      unfold slopeC
      rw [List.filter_cons_of_pos (p:=fun v : PowerTerm=>decide (v.c=1)) (a:=m) (decide_eq_true e),List.map_cons]
    rw [a,b,cons,e,pow_one,mul_add,add_left_comm]

theorem separated (a l : K) (z : Fin 11→K) (j : Fin 11) :
    liftRow a l z j=constantPart a l (clearVec 1 0 z) j+
      z 6*coefficient a l (clearVec 1 0 z) j := by
  have same (i : Fin 13) (hi : i≠8) :
      packed a l z i=packed a l (clearVec 1 0 z) i := by
    fin_cases i
    · exact Eq.refl a
    · exact Eq.refl l
    · exact Eq.refl (z 0)
    · exact Eq.refl (z 1)
    · exact Eq.refl (z 2)
    · exact Eq.refl (z 3)
    · exact (one_mul (z 4)).symm
    · exact Eq.refl (z 5)
    · exact (hi rfl).elim
    · exact Eq.refl (z 7)
    · exact Eq.refl (z 8)
    · exact Eq.refl (z 9)
    · exact Eq.refl (z 10)
  exact (packed_eq a l z j).symm.trans
    (affine_read (packed a l z) (packed a l (clearVec 1 0 z)) same (powers j) (affineC j))

theorem plainC (a l : K) (z : Fin 11→K) (j : Fin 11) (h : j.val<4) :
    coefficient a l z j=0 := by
  exact congrArg (readPoly (packed a l z)) (frontC j h)

end

#print axioms fixedC
#print axioms slopeC
#print axioms affineC
#print axioms frontC
#print axioms read_map
#print axioms pack_map
#print axioms constantPart
#print axioms coefficient
#print axioms constant_map
#print axioms coefficient_map
#print axioms affine_read
#print axioms separated
#print axioms plainC

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
