import FirstPoleTiedRead

/-! Substitute arbitrary integer constants into a list of monomials before comparing it with an archived system. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

def pin (c : Fin 11 → Option ℤ) (t : Term) : Term :=
  ⟨t.c*(∏ i,((c i).getD 1)^(t.e i)),fun i => if (c i).isSome then 0 else t.e i⟩

def setAt {K : Type} [CommRing K] (c : Fin 11 → Option ℤ)
    (w : Fin 11 → K) (i : Fin 11) : K :=
  match c i with
  | none => w i
  | some z => z

variable {K : Type} [CommRing K]

theorem pin_term (c : Fin 11 → Option ℤ) (w : Fin 11 → K) (t : Term) :
    termEval w (pin c t)=termEval (setAt c w) t := by
  simp only [pin,termEval,Int.cast_mul,Int.cast_prod,Int.cast_pow,mul_assoc,
    ←Finset.prod_mul_distrib]
  apply congrArg ((t.c:K)*·)
  apply Finset.prod_congr rfl
  intro i _
  cases h : c i <;> simp [setAt,h]

theorem pin_list (c : Fin 11 → Option ℤ) (w : Fin 11 → K) (p : List Term) :
    evalTerms (p.map (pin c)) w=evalTerms p (setAt c w) := by
  simp only [evalTerms,List.map_map,Function.comp_def,pin_term]

def avoids (b : Fin 11 → Bool) (p : List Term) :=
  p.all (fun t => decide (∀ i,b i=true → t.e i=0))

theorem erase_unused (b : Fin 11 → Bool) (p : List Term) (h : avoids b p=true)
    (w v : Fin 11 → K) (e : ∀ i,b i=false → v i=w i) : evalTerms p v=evalTerms p w := by
  unfold evalTerms
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have z : ∀ i,b i=true → t.e i=0 := of_decide_eq_true (List.all_eq_true.mp h t ht)
  unfold termEval
  apply congrArg ((t.c:K)*·)
  apply Finset.prod_congr rfl
  intro i _
  cases hi : b i
  · rw [e i hi]
  rw [z i hi,pow_zero,pow_zero]

#print axioms pin_term
#print axioms pin_list
#print axioms erase_unused
end
end MultiplicationBudget.BReflection.Balanced.Blowup
