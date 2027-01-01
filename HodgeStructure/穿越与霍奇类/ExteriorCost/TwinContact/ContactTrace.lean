import ContactGate
namespace TwinContact
variable {R : Type*} [CommRing R] {q : ℕ} {t : R}

def bigTrace {n : ℕ} (A : Big R n) := ∑ i, Matrix.trace (A i i)

theorem trace_D (h : R) (q i : ℕ) : Matrix.trace (diagD h q i)=0 := by
  unfold diagD
  split <;> simp [Matrix.trace,Fin.sum_univ_two]

theorem trace_YD (x h : R) (hq : 2≤q) (i : ℕ) :
    Matrix.trace (diagY x h q i * diagD h q i) =
       (if i=0 then x*h else 0) + (if i+2=2*q then x*h else 0) := by
  by_cases a : i=0
  · have e : level q i=1 := by unfold level;omega
    rw [diagY,e]
    simp [diagD,a,show 2≠2*q by omega,Matrix.trace,Fin.sum_univ_two]
  by_cases b : i+2=2*q
  · have e : level q i=1 := by unfold level;omega
    simp [diagY,diagD,e,a,b,Matrix.trace,Fin.sum_univ_two]
  simp [diagD,a,b]

theorem trace_arrow (x h t : R) (q : ℕ) : bigTrace (arrow x h t q)=0 := by
  unfold bigTrace
  apply Finset.sum_eq_zero
  intro i _
  rw [arrow,Matrix.add_apply,Matrix.smul_apply,at_slot,ite_eq_left rfl,down,Matrix.of_apply,
      ite_eq_right (by omega),zero_add,Matrix.trace_smul,trace_D,smul_zero]

theorem trace_step (x h : R) (ht : t*t=0) (hq : 2≤q) (i : Fin (2*q-1)) :
    Matrix.trace ((branch x h t q * arrow x h t q) i i) =
       t*((if i.val=0 then x*h else 0) + (if i.val+2=2*q then x*h else 0)) := by
  rw [branch,arrow,dual ht,calc_in,Matrix.add_apply,slot_mul,down,Matrix.of_apply,
      ite_eq_right (by omega),mul_zero,zero_add,Matrix.smul_apply,Matrix.trace_smul,
      Matrix.add_apply,slot_mul,at_slot,at_slot,ite_eq_left rfl,ite_eq_left rfl,
      Matrix.trace_add,trace_YD x h hq,smul_eq_mul]
  have hc : Matrix.trace (incoming x h q i)=0 := by
    unfold incoming
    split
    · exact trace_turn ..
    · simp
  rw [hc,add_zero]

theorem trace_main (x h : R) (ht : t*t=0) (hq : 2≤q) :
    bigTrace (branch x h t q * arrow x h t q) = 2*x*h*t := by
  let lo : Fin (2*q-1) := ⟨0,by omega⟩
  let hi : Fin (2*q-1) := ⟨2*q-2,by omega⟩
  have h₀ (i : Fin (2*q-1)) : i.val=0 ↔ i=lo :=
    ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩
  have h₁ (i : Fin (2*q-1)) : i.val+2=2*q ↔ i=hi := by
    constructor
    · intro he
      apply Fin.ext
      change i.val=2*q-2
      omega
    · rintro rfl
      change 2*q-2+2=2*q
      omega
  unfold bigTrace
  simp_rw [trace_step x h ht hq,h₀,h₁,←Finset.mul_sum,Finset.sum_add_distrib]
  simp
  ring

end TwinContact
