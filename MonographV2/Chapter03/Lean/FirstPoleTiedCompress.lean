import FirstPoleTiedFrame

/-! Recover the square of the odd scale as the second coordinate of the archived inputs. Pole numerators are kept at one. -/
namespace MultiplicationBudget.BReflection.Balanced.Central
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 6800000

def replaceOdd {K : Type*} (H : K) (w : Fin 11 → K) : Fin 11 → K :=
  ![w 0,H,w 2,w 3,w 4,w 5,w 6,w 7,w 8,w 9,w 10]

def withPower (t : Term) : Term :=
  ⟨t.c,![t.e 0,powerH t.e,t.e 2,t.e 3,t.e 4,t.e 5,t.e 6,t.e 7,t.e 8,t.e 9,t.e 10]⟩

def rows (u c : Bool) (j : Fin 11) :=
  (face ⟨false,false,u,c⟩ j).map withPower

variable {K : Type} [CommRing K]

theorem selected (H : K) (w : Fin 11 → K) (b : w 1=1) (t : Term) :
    termEval (replaceOdd H w) (withPower t)=liftTerm H 1 w t := by
  rw [liftTerm,termEval_explicit,termEval_explicit]
  change (t.c:K)*w 0^(t.e 0)*H^(powerH t.e)*w 2^(t.e 2)*w 3^(t.e 3)*w 4^(t.e 4)*w 5^(t.e 5)*w 6^(t.e 6)*w 7^(t.e 7)*w 8^(t.e 8)*w 9^(t.e 9)*w 10^(t.e 10)=_
  rw [b,one_pow,one_pow]
  ring

theorem single (u c : Bool) (j : Fin 11) (H : K) (w : Fin 11 → K)
    (b : w 1=1) (t : Term) :
    clearedTerm j H 1 (bit u) (bit c) w t=
      if keep ⟨false,false,u,c⟩ j t then termEval (replaceOdd H w) (withPower t) else 0 := by
  rw [selected H w b]
  simp only [clearedTerm,bit_pow,keep,Bool.and_eq_true]
  split_ifs <;> simp_all

theorem list_eq (u c : Bool) (j : Fin 11) (H : K) (w : Fin 11 → K) (b : w 1=1) :
    evalTerms (rows u c j) (replaceOdd H w)=clearedRow H 1 (bit u) (bit c) w j := by
  have f (ts : List Term) :
      (((ts.filter (keep ⟨false,false,u,c⟩ j)).map withPower).map
        (termEval (replaceOdd H w))).sum=
        (ts.map (clearedTerm j H 1 (bit u) (bit c) w)).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons,List.sum_cons,single u c j H w b]
      rw [List.map_map] at ih
      cases h : keep ⟨false,false,u,c⟩ j t <;> simp [h,ih]
  exact f (terms j)

section
open IsLocalRing
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation E Γ} {z : Fin 11 → E} {R : E}

theorem ordinary (p : Frame V R 1 z) :
    ∀ j,evalTerms (rows (hasPole V (z 7)) (hasPole V (z 8)) j)
      (replaceOdd (ground V R) (picture V z))=0 := by
  intro j
  have e := p.reduce j
  rw [ground_one] at e
  rw [list_eq _ _ _ _ _ (picture_one (by decide) (by decide) p.b)]
  exact e
end

#print axioms selected
#print axioms single
#print axioms list_eq
#print axioms ordinary
end
end MultiplicationBudget.BReflection.Balanced.Central
