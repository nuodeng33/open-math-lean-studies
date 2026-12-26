module
public import Packet16.Groups

/-! A row can also be accumulated by grouping equal coefficients. Each
group contains at most 2048 vectors, so that every sum of 16-bit words
is exact. Only the sum of a group needs a scalar multiplication. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Grouped
set_option maxHeartbeats 1300000
set_option maxRecDepth 28000

structure Cell (s : Scheme) (m d : ℕ) where
  value : ℕ
  small : Short.Small value 31
  sound : Good s (Short.expand m d value)

variable {s : Scheme} {m d : ℕ}

def fromMask {b : ℕ} (h : Short.Small b 31) (x : ℕ)
    (hx : x &&& b = x) (hv : Good s (Short.expand m d x)) : Cell s m d :=
  ⟨x,by have e := Short.small_mask x h; rw [hx] at e; exact e,hv⟩

def fromGroup (g : Short.Bucket s m d) (i : ℕ) (hi : i < g.values.length) :
    Cell s m d :=
  let a := g.values[i]
  let h := g.valid a (List.getElem_mem _)
  ⟨a,h.1,h.2⟩

def subtotal : List (Cell s m d) → ℕ
  | [] => 0
  | x::xs => x.value + subtotal xs

theorem subtotal_small (xs : List (Cell s m d)) (h : xs.length ≤ 2048) :
    Short.Small (subtotal xs) (xs.length*31) := by
  induction xs with
  | nil => exact Short.small_zero
  | cons x xs ih =>
    rw [List.length_cons] at h
    have hz := Short.small_lin 1 x.small (ih (by omega))
      (by unfold Short.R; omega)
    rw [one_mul,one_mul] at hz
    rw [subtotal,List.length_cons,show (xs.length+1)*31=31+xs.length*31 by omega]
    exact hz

theorem subtotal_sound (hm : Bound m 1) (xs : List (Cell s m d))
    (h : xs.length ≤ 2048) :
    Partial s (Short.expand m d (subtotal xs)) (xs.length*U) := by
  induction xs with
  | nil =>
    rw [subtotal,Short.expand_zero,List.length_nil,Nat.zero_mul]
    exact partial_zero s
  | cons x xs ih =>
    rw [List.length_cons] at h
    have he := Short.expand_linear hm d 1 x.small (subtotal_small xs (by omega))
      (by unfold Short.R; omega)
    rw [one_mul,one_mul] at he
    rw [subtotal,he,List.length_cons,show (xs.length+1)*U=U+xs.length*U by
      unfold U; omega]
    exact join (fun _ => x.sound) (ih (by omega))

theorem scale {x k : ℕ} (a : ℕ) (h : Partial s x k) :
    Partial s (a*x) (a*k) := by
  by_cases hz : a=0
  · subst a
    rw [zero_mul,zero_mul]
    exact partial_zero s
  intro lim
  have hk := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero hz)) lim
  obtain ⟨hb,hv⟩ := h hk
  have hc : a*k+0 < B := by simpa only [Nat.add_zero] using lim
  refine ⟨by simpa only [Nat.add_zero] using bound_muladd a hb (bound_zero 0) hc,?_⟩
  intro A _ hp z ho
  have ht := dot_muladd (s.basis z) s.dim a hb (bound_zero 0) hc
  rw [Nat.add_zero,hv hp z ho,mul_zero,dot_zero,zero_add] at ht
  exact ht

abbrev Groups (s : Scheme) (m d : ℕ) := List (ℕ × List (Cell s m d))

def fits (gs : Groups s m d) : Bool :=
  gs.all (fun g => Nat.ble g.1 31 && Nat.ble g.2.length 2048)

def total : Groups s m d → ℕ
  | [] => 0
  | (a,xs)::gs => a*Short.expand m d (subtotal xs) + total gs

theorem total_sound (hm : Bound m 1) (gs : Groups s m d) (h : fits gs=true) :
    Partial s (total gs) (gs.length*(31*(2048*U))) := by
  induction gs with
  | nil => rw [total,List.length_nil,Nat.zero_mul]; exact partial_zero s
  | cons g gs ih =>
    obtain ⟨a,xs⟩ := g
    simp only [fits,List.all_cons,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨ha,hl⟩,ht⟩ := h
    have bound := Nat.mul_le_mul ha (Nat.mul_le_mul_right U hl)
    rw [total,List.length_cons]
    apply Short.enlarge (join (scale a (subtotal_sound hm xs hl)) (ih ht))
    rw [Nat.add_mul,one_mul,add_comm (gs.length*_)]
    exact Nat.add_le_add_right bound _

theorem verify (hs : Valid s) (hm : Bound m 1) (v : ℕ) (gs : Groups s m d)
    (hf : fits gs=true)
    (hc : eqCheck s v (total gs) (gs.length*(31*(2048*U))) = true) : Good s v :=
  reduce hs v (total_sound hm gs hf) hc

#print axioms subtotal_small
#print axioms subtotal_sound
#print axioms scale
#print axioms total_sound
#print axioms verify
end MultiplicationBudget.BReflection.TransferWide.Packet.Grouped
