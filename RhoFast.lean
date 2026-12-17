module

public import RhoMatrices

@[expose] public section

/-! Same exact coefficient multiplication, now one summation and guarded
zero skips per result coefficient. This changes cost, not acceptance. -/
open scoped BigOperators

namespace IE28.Rho

def partner (k i : Fin 11) : Fin 11 :=
  ⟨(k.val+11-i.val)%11, Nat.mod_lt _ (by decide)⟩

def mulFast (a b : C) : C := fun k =>
  ∑ i : Fin 11, if a i = 0 then 0 else
    a i*b (partner k i) * (if 11 ≤ i.val+(partner k i).val then (Nat.factorial 11 : ℚ) else 1)

theorem partner_eq (k i j : Fin 11) :
    k.val = (i.val+j.val)%11 ↔ j = partner k i := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  constructor
  · intro h
    apply Fin.ext
    change j.val = (k.val+11-i.val)%11
    omega
  · intro h
    subst j
    simp only [partner]
    omega

theorem mulFast_eq (a b : C) : mulFast a b = mul a b := by
  funext k
  unfold mulFast mul
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (partner k i) (Finset.mem_univ _)]
  · rw [if_pos ((partner_eq _ _ _).mpr rfl)]
    by_cases h : a i = 0 <;> simp [h]
  · intro j _ hj
    rw [if_neg (fun H => hj ((partner_eq _ _ _).mp H))]

def rightFast (A : Fin 11 → Fin 11 → C) (v : Fin 11 → C) (i : Fin 11) : C :=
  ∑ j, mulFast (A i j) (v j)

def leftFast (A : Fin 11 → Fin 11 → C) (w : Fin 11 → C) (j : Fin 11) : C :=
  ∑ i, mulFast (w i) (A i j)

def pairFast (v w : Fin 11 → C) : C :=
  ∑ i, mulFast (v i) (w i)

theorem rightFast_eq (A : Fin 11 → Fin 11 → C) (v : Fin 11 → C) (i : Fin 11) :
    rightFast A v i = rightStep A v i := by simp [rightFast,rightStep,mulFast_eq]

theorem leftFast_eq (A : Fin 11 → Fin 11 → C) (w : Fin 11 → C) (i : Fin 11) :
    leftFast A w i = leftStep A w i := by simp [leftFast,leftStep,mulFast_eq]

theorem pairFast_eq (v w : Fin 11 → C) :
    pairFast v w = pair v w := by simp [pairFast,pair,mulFast_eq]

#print axioms IE28.Rho.mulFast_eq

end IE28.Rho
