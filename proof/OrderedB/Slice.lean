module

public import OrderedB.Shift

/-! The omitted equalities cut out a graph, while the two target slots give coordinates for all true fibres. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type*} [CommRing R] (z : Rest R) (u v : R)

def pivot := (V z u v).coeff 3 - (V z u v).coeff 6 * (W z u v).coeff 1 -
  (V z u v).coeff 5 * (W z u v).coeff 2 + 2 * (W z u v).coeff 2 * (W z u v).coeff 1

def e2 := (P z u v).coeff 10 + alpha z * (L z u v).coeff 6

def e1 := (P z u v).coeff 9 - alpha z *
  ((V z u v).coeff 6 * pivot z u v - (L z u v).coeff 5)

def old : Prop := e2 z u v = 0 ∧ e1 z u v = 0

def section2 := -e2 z 0 0
def section1 := -e1 z 0 0

def oldOutput := Y z (section2 z) (section1 z)

def slot2 (y : R[X]) := y.coeff 22 - (Y z 0 0).coeff 22
def slot1 (y : R[X]) := y.coeff 21 - (Y z 0 0).coeff 21

def recover (y : R[X]) := Y z (slot2 z y) (slot1 z y)

variable [Nontrivial R]

theorem freely (s r : R) :
    e2 z (u+s) (v+r) = e2 z u v + s ∧ e1 z (u+s) (v+r) = e1 z u v + r := by
  obtain ⟨h₂,h₁,_⟩ := residual_change z u v s r
  have hv := (quotient_change z u v s r).1
  unfold e2 e1 pivot L W
  rw [h₂,h₁,hv]
  constructor <;> ring

theorem free_origin : e2 z u v = e2 z 0 0 + u ∧ e1 z u v = e1 z 0 0 + v := by
  simpa only [zero_add] using freely z 0 0 u v

theorem old_iff : old z u v ↔ u = section2 z ∧ v = section1 z := by
  rw [old,(free_origin z u v).1,(free_origin z u v).2,section2,section1]
  simp only [add_eq_zero_iff_neg_eq,eq_comm (a := u),eq_comm (a := v)]

theorem exists_unique_errors (b a : R) :
    ∃! p : R × R, e2 z p.1 p.2 = b ∧ e1 z p.1 p.2 = a := by
  refine ⟨(b-e2 z 0 0,a-e1 z 0 0),?_,?_⟩
  · dsimp
    rw [(free_origin z (b-_) (a-_)).1,(free_origin z (b-_) (a-_)).2]
    constructor <;> ring
  · rintro ⟨s,r⟩ ⟨h₂,h₁⟩
    dsimp at h₂ h₁
    rw [(free_origin z _ _).1] at h₂
    rw [(free_origin z _ _).2] at h₁
    rw [← h₂,← h₁]
    apply Prod.ext <;> dsimp <;> ring

theorem read_slots :
    slot2 z (Y z u v) = u ∧ slot1 z (Y z u v) = v := by
  have ⟨h₂,h₁,_⟩ := raw_change z 0 0 u v
  simp only [zero_add] at h₂ h₁
  rw [slot2,slot1,h₂,h₁]
  constructor <;> ring

theorem recover_slots (y : R[X]) :
    (recover z y).coeff 22 = y.coeff 22 ∧ (recover z y).coeff 21 = y.coeff 21 := by
  have ⟨h₂,h₁,_⟩ := raw_change z 0 0 (slot2 z y) (slot1 z y)
  simp only [zero_add] at h₂ h₁
  rw [recover,h₂,h₁,slot2,slot1]
  constructor <;> ring

def rawFiber (y : R[X]) := {w : Rest R × R × R // Y w.1 w.2.1 w.2.2 = y}

def reducedFiber (y : R[X]) := {z : Rest R // recover z y = y}

omit [Nontrivial R] in
lemma raw_slot_unique {y : R[X]} (hu : slot2 z y = u) (hv : slot1 z y = v) :
    recover z y = Y z u v := by rw [recover,hu,hv]

theorem recovered {y : R[X]} (hy : Y z u v = y) : recover z y = y := by
  subst y
  exact raw_slot_unique _ _ _ (read_slots _ _ _).1 (read_slots _ _ _).2

def reduceFiber (y : R[X]) : rawFiber y ≃ reducedFiber y where
  toFun w := ⟨w.val.1,recovered _ _ _ w.property⟩
  invFun w := ⟨(w.val,slot2 w.val y,slot1 w.val y),w.property⟩
  left_inv := by
    rintro ⟨⟨z,u,v⟩,he⟩
    apply Subtype.ext
    change (z,slot2 z y,slot1 z y) = (z,u,v)
    change Y z u v = y at he
    rw [← he,(read_slots z u v).1,(read_slots z u v).2]
  right_inv := fun _ => rfl

theorem fiber_card (y : R[X]) : Nat.card (rawFiber y) = Nat.card (reducedFiber y) :=
  Nat.card_congr (reduceFiber y)

end
end MultiplicationBudget.OrderedB
