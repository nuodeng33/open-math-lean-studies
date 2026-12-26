module
public import Packet16.Digits
public import Packet16.Mask

/-! Accumulate each block in short lanes, expand once and apply the
ordinary characteristic-p test to the exact integer row. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Short
set_option maxHeartbeats 700000

def Bank (s : Scheme) (m d : ℕ) (xs : List ℕ) :=
  ∀ x ∈ xs, Small x 31 ∧ Good s (expand m d x)

structure Bucket (s : Scheme) (m d : ℕ) where
  values : List ℕ
  size : values.length ≤ 64
  valid : Bank s m d values

variable {s : Scheme} {m d : ℕ}

theorem empty (s : Scheme) (m d : ℕ) : Bank s m d [] := by
  intro _ h
  cases h

theorem push {x b : ℕ} {xs : List ℕ} (hb : Small b 31)
    (h : Good s (expand m d (x &&& b))) (ht : Bank s m d xs) :
    Bank s m d ((x &&& b)::xs) := by
  intro t hyp
  rcases List.mem_cons.mp hyp with rfl | e
  · exact ⟨small_mask x hb,h⟩
  · exact ht t e

def wave : ℕ → List ℕ → ℕ
  | _,[] => 0
  | a,x::xs =>
    if Nat.beq a 0 then 0 else
    let c := a%32
    let y := wave (a/32) xs
    if Nat.beq c 0 then y else c*x+y

theorem wave_step (a x : ℕ) (xs : List ℕ) :
    wave a (x::xs) = a%32*x + wave (a/32) xs := by
  rw [wave]
  split
  · rename_i h
    rw [Nat.beq_eq] at h
    subst a
    cases xs <;> simp [wave]
  · dsimp only
    split
    · rename_i h
      rw [Nat.beq_eq] at h
      rw [h,zero_mul,zero_add]
    · rfl

theorem wave_small (xs : List ℕ) (hs : Bank s m d xs) (hl : xs.length ≤ 64) (a : ℕ) :
    Small (wave a xs) (xs.length*961) := by
  induction xs generalizing a with
  | nil => exact small_zero
  | cons x xs ih =>
    rw [List.length_cons] at hl
    have h := (hs x (by simp)).1
    have ht := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) (by omega) (a/32)
    have hb : a%32*31+xs.length*961 < R := by unfold R; omega
    have he := small_lin (a%32) h ht hb
    rw [wave_step,List.length_cons]
    intro i
    exact (he i).trans (by omega)

theorem enlarge {k l z : ℕ} (h : Partial s z k) (hk : k ≤ l) : Partial s z l := by
  intro hl
  obtain ⟨ha,hb⟩ := h (lt_of_le_of_lt hk hl)
  exact ⟨fun i => (ha i).trans hk,hb⟩

theorem wave_sound (hm : Bound m 1) {xs : List ℕ} (hs : Bank s m d xs)
    (hl : xs.length ≤ 64) (a : ℕ) :
    Partial s (expand m d (wave a xs)) (xs.length*(31*U)) := by
  induction xs generalizing a with
  | nil =>
    rw [wave,expand_zero]
    exact partial_zero s
  | cons x xs ih =>
    rw [List.length_cons] at hl
    obtain ⟨h,hg⟩ := hs x (by simp)
    have ht : Bank s m d xs := fun z hz => hs z (List.mem_cons_of_mem _ hz)
    have hw := wave_small xs ht (by omega) (a/32)
    have hb : a%32*31+xs.length*961 < R := by unfold R;omega
    rw [wave_step,List.length_cons,expand_linear hm d _ h hw hb]
    exact enlarge (add (a%32) hg (ih ht (by omega) (a/32))) (by unfold U;omega)

abbrev Mix (s : Scheme) (m d : ℕ) := List (ℕ × Bucket s m d)
def total : Mix s m d → ℕ
  | [] => 0
  | (a,b)::bs => expand m d (wave a b.values) + total bs

theorem combine_sound (hm : Bound m 1) (bs : Mix s m d) :
    Partial s (total bs) (bs.length * (64*31*U)) := by
  induction bs with
  | nil => rw [total,List.length_nil,Nat.zero_mul];exact partial_zero s
  | cons b bs ih =>
    obtain ⟨a,g⟩ := b
    rw [total,List.length_cons]
    exact enlarge (join (wave_sound hm g.valid g.size a) ih) (by
      have h := g.size
      unfold U
      omega)

theorem verify (hs : Valid s) (hm : Bound m 1) (v : ℕ) (bs : Mix s m d)
    {z k : ℕ} (hz : Partial s z k)
    (hc : eqCheck s v (total bs + z) (bs.length*(64*31*U)+k) = true) : Good s v :=
  reduce hs v (join (combine_sound hm bs) hz) hc

def unpack (mask size code : ℕ) :=
  (code &&& mask) + (((code >>> 5) &&& mask) <<< size) + (((code >>> 10) &&& mask) <<< (2*size))

#print axioms wave_small
#print axioms wave_sound
#print axioms verify
end MultiplicationBudget.BReflection.TransferWide.Packet.Short
