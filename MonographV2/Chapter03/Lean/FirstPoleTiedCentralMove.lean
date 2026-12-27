import FirstPoleTiedCentralActual

/-! Put the two affine parameters into the slots freed by the vanishing coordinates. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

open MF25.ReflectionSixthPacket.RatJet (digit64)

def letters (m : ℕ) : Fin 15 → ℕ := ![digit64 m 0,0,digit64 m 2,digit64 m 3,digit64 m 4,0,digit64 m 6,0,0,0,0,digit64 m 11,digit64 m 12,0,0]
def rearrange (a : ℕ × ℤ) : Term :=
  let m := a.1
  ⟨a.2,![digit64 m 0,digit64 m 11,digit64 m 2,digit64 m 3,digit64 m 4,0,digit64 m 6,0,digit64 m 12,0,0]⟩

def clean (p : IP) := p.all (fun a => decide (Sparse.encode 15 (letters a.1)=a.1))

theorem bounded_digit (m : ℕ) : ∀ i,digit64 m i<64 := by
  intro i
  induction i generalizing m with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ i ih => exact ih (m/64)

theorem letters_small (m : ℕ) : ∀ i,letters m i<64 := by
  intro i
  fin_cases i
  · exact bounded_digit m 0
  · exact Nat.zero_lt_succ _
  · exact bounded_digit m 2
  · exact bounded_digit m 3
  · exact bounded_digit m 4
  · exact Nat.zero_lt_succ _
  · exact bounded_digit m 6
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact bounded_digit m 11
  · exact bounded_digit m 12
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _

variable {K : Type} [CommRing K]

def columns (z : State K) (β ℓ : K) : Fin 11 → K :=
  ![z.w 0,z.H,z.w 2,z.w 3,z.w 4,β,z.w 6,ℓ,z.S,(0:K),(0:K)]

theorem move_key (z : State K) (β ℓ : K) (m : ℕ) (v : ℤ)
    (hm : Sparse.encode 15 (letters m)=m) :
    termEval (columns z β ℓ) (rearrange (m,v))=
      (v:K)*TransferBase64.evalMKey (vec z.H z.S z.w) 15 0 m := by
  have key := eval_encode (vec z.H z.S z.w) 15 0 (letters m) (letters_small m)
  rw [hm] at key
  rw [termEval_explicit,key]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero]
  change (v:K)*z.w 0^(digit64 m 0)*z.H^(digit64 m 11)*z.w 2^(digit64 m 2)*z.w 3^(digit64 m 3)*z.w 4^(digit64 m 4)*β^(0)*z.w 6^(digit64 m 6)*ℓ^(0)*z.S^(digit64 m 12)*(0:K)^(0)*(0:K)^(0)=
    (v:K)*(z.w 0^(digit64 m 0)*(z.w 1^(0)*(z.w 2^(digit64 m 2)*(z.w 3^(digit64 m 3)*(z.w 4^(digit64 m 4)*(z.w 5^(0)*(z.w 6^(digit64 m 6)*(z.w 7^(0)*(z.w 8^(0)*(z.w 9^(0)*(z.w 10^(0)*(z.H^(digit64 m 11)*(z.S^(digit64 m 12)*((0:K)^(0)*((0:K)^(0)*(1))))))))))))))))
  ring

theorem move_list (z : State K) (β ℓ : K) (p : IP) (h : clean p=true) :
    evalTerms (p.map rearrange) (columns z β ℓ)=z.ev p := by
  unfold evalTerms State.ev
  induction p with
  | nil => rfl
  | cons a p ih =>
    obtain ⟨m,v⟩ := a
    rw [clean,List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.map_cons,List.sum_cons,move_key z β ℓ m v (of_decide_eq_true h.1),
      ih h.2,Sparse.read]

#print axioms bounded_digit
#print axioms letters_small
#print axioms move_key
#print axioms move_list
end
end MultiplicationBudget.BReflection.Balanced.Compensated
