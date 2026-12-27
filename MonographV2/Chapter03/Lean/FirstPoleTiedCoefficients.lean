import SixthBranchExpressions
import BReflection.WeightedInitialForm

/-! Read a packed list of integer terms as a homogeneous polynomial in eleven inputs. The first rational jet position is unused. -/
namespace MultiplicationBudget.BReflection.Balanced
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000


structure Term where
  c : ℤ
  e : Fin 11 → ℕ

abbrev Codes := List (ℕ × ℤ)
def decode (k : ℕ × ℤ) : Term := ⟨k.2,fun i => digit64 k.1 i.val⟩
def asRat (k : ℕ × ℤ) : ℕ × ℚ := (k.1*64,k.2)
def words {A : Type} [Zero A] (v : Fin 11 → A) : ℕ → A
  | 0 => 0
  | j+1 => v ⟨j%11, Nat.mod_lt _ (by decide)⟩

def termEval {A : Type*} [CommRing A] (v : Fin 11 → A) (t : Term) : A :=
  (t.c:A) * ∏ i, v i ^ (t.e i)

def evalTerms {A : Type*} [CommRing A] (ts : List Term) (v : Fin 11 → A) : A :=
  (ts.map (termEval v)).sum

variable {A B : Type*} [CommRing A] [CommRing B]

theorem termEval_map (φ : A →+* B) (v : Fin 11 → A) (t : Term) :
    φ (termEval v t)=termEval (φ ∘ v) t := by simp [termEval,map_prod]

theorem evalTerms_map (φ : A →+* B) (v : Fin 11 → A) (ts : List Term) :
    φ (evalTerms ts v)=evalTerms ts (φ ∘ v) := by
  simp only [evalTerms,map_list_sum,List.map_map,Function.comp_def,termEval_map]

theorem key_prod (x : ℕ → A) (n j k : ℕ) (h : k<64^n) :
    evalMKey x (n+31) j k=∏ i : Fin n,x (j+i.val)^(digit64 k i.val) := by
  induction n generalizing j k with
  | zero =>
    have hz : k=0 := by rw [pow_zero] at h; omega
    simp [hz,evalMKey_zero]
  | succ n ih =>
    have hd : k/64 < 64^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<64),←pow_succ]
      exact h
    rw [show n+1+31=n+31+1 by omega,evalMKey,ih (j+1) (k/64) hd,Fin.prod_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ,Nat.add_zero,digit64]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [show j+1+i.val=j+(i.val+1) by omega]

variable {K : Type} [CommRing K] [Algebra ℚ K]

omit [Algebra ℚ K] in
theorem key_word (v : Fin 11 → K) (k : ℕ) (hk : k<64^11) :
    evalMKey (words v) 43 0 (k*64)=∏ i : Fin 11,v i^(digit64 k i.val) := by
  rw [evalMKey,Nat.mul_mod_left,pow_zero,one_mul,Nat.mul_div_cancel _ (by decide : 0<64)]
  rw [show 42=11+31 by decide,key_prod (words v) 11 1 k hk]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.add_comm,words]
  congr 2
  exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem code_values (v : Fin 11 → K) (ts : Codes)
    (h : ts.all (fun t => decide (t.1<64^11))=true) :
    value (words v) (ts.map asRat)=evalTerms (ts.map decode) v := by
  unfold value evalTerms
  induction ts with
  | nil => simp [evalR]
  | cons t ts ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,evalR,ih h.2]
    simp only [asRat,key_word v t.1 h.1,map_intCast,termEval,decode]

#print axioms termEval_map
#print axioms evalTerms_map
#print axioms key_prod
#print axioms key_word
#print axioms code_values
end
end MultiplicationBudget.BReflection.Balanced
