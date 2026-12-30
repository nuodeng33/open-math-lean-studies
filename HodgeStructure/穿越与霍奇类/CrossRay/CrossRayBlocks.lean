import CrossRayOrders

namespace CrossRay

def basis (a : Kind) := [1,index a - 1,index a + 1,total a - 1]

def negSum (a : Kind) (k : ℕ) : ℕ :=
  ((residues a).map (fun r => (total a - (k*r)%total a)%total a)).sum

def hol (a : Kind) (k : ℕ) : ℕ := negSum a k / total a - 1

theorem primitive (a : Kind) : (List.range (total a)).filter
    (fun k => Nat.gcd k (total a) == 1) = basis a := by
  cases a <;> decide

theorem hodge (a : Kind) :
    (basis a).map (hol a) = [2,1,1,0] ∧
    ∀ k ∈ basis a, negSum a k = (hol a k+1)*total a := by
  cases a <;> decide

structure Triple where
  e : ℕ
  x : ℕ
  y : ℕ
deriving DecidableEq, Repr

def action (a : Kind) (t : Triple) : Prop :=
  (2*t.e+2*t.x) % total a = 0 ∧
  ((index a - 1)*t.x+t.y) % total a = 0

instance decAction (a : Kind) (t : Triple) : Decidable (action a t) := by
  unfold action
  infer_instance

def setOfFour (a : Kind) :=
    [Triple.mk 1 (index a - 1) (total a - 1),
     Triple.mk 1 (total a - 1) (index a - 1),
     Triple.mk (index a - 1) 1 (index a+1),
     Triple.mk (index a - 1) (index a+1) 1]

def allTriples (a : Kind) := [1,index a - 1].flatMap (fun e =>
   (basis a).flatMap (fun x => (basis a).map (fun y => Triple.mk e x y)))

theorem targets (a : Kind) :
    (allTriples a).filter (fun t => decide (action a t)) = setOfFour a := by
  cases a <;> decide

theorem selected (a : Kind) {t : Triple} (ht : t ∈ setOfFour a) :
    t ∈ allTriples a ∧ action a t := by
  rw [← targets] at ht
  obtain ⟨h₁,h₂⟩ := List.mem_filter.mp ht
  exact ⟨h₁,of_decide_eq_true h₂⟩

theorem no_top (a : Kind) :
    ∀ t ∈ setOfFour a,
       (t.e = 1 → hol a t.x = 0 ∨ hol a t.y = 0) ∧
       (t.e = index a - 1 → hol a t.x = 2 ∨ hol a t.y = 2) := by
  cases a <;> decide

end CrossRay
