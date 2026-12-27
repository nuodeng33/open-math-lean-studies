import FirstPoleTiedGraded

/-! Read all eleven digits in the original order. The two additional scale slots and the last pair of auxiliary slots are zero. -/
namespace MultiplicationBudget.BReflection.Balanced.Blowup
noncomputable section
set_option maxRecDepth 62000
set_option maxHeartbeats 8000000

def digitsOK (t : Term) := decide (t.e 0<64 ∧ t.e 1<64 ∧ t.e 2<64 ∧ t.e 3<64 ∧ t.e 4<64 ∧ t.e 5<64 ∧ t.e 6<64 ∧ t.e 7<64 ∧ t.e 8<64 ∧ t.e 9<64 ∧ t.e 10<64)

def alignedKey (t : Term) : ℕ × ℤ :=
  (t.e 0+64*(t.e 1+64*(t.e 2+64*(t.e 3+64*(t.e 4+64*(t.e 5+64*(t.e 6+64*(t.e 7+64*(t.e 8+64*(t.e 9+64*(t.e 10+64*(0))))))))))),t.c)

theorem quick_compare {p : List Term} {cs : Codes}
    (h : p.all digitsOK=true)
    (m : Sparse.normalize (p.map alignedKey)=cs)
    (k : cs.all (fun a => decide (a.1<64^11))=true) :
    same p cs=true := by
  have keys : alignedKey=pair := by funext t; rfl
  rw [keys] at m
  rw [same,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,m⟩,k⟩
  apply List.all_eq_true.mpr
  intro t ht
  have a := List.all_eq_true.mp h t ht
  rw [digitsOK,decide_eq_true_eq] at a
  apply decide_eq_true
  intro i
  fin_cases i
  · exact a.1
  · exact a.2.1
  · exact a.2.2.1
  · exact a.2.2.2.1
  · exact a.2.2.2.2.1
  · exact a.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.2.1
  · exact a.2.2.2.2.2.2.2.2.2.2
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _

#print axioms quick_compare
end
end MultiplicationBudget.BReflection.Balanced.Blowup
