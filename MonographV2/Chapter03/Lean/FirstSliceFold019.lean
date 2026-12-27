module
public import FirstSliceFourLane019

/-! Fold each 16-bit sum into base-32 digits. In characteristic 31 the
sum of those digits has the original value, and is at most 125. -/

@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Four
open Short
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

structure Mask (d k m : ℕ) : Prop where
  small : Small m k
  full : ∀ i, i < d → cell m i = k

theorem mask (d k m : ℕ) (hk : k < R) (h : m+k*R^d=R*m+k) : Mask d k m := by
  refine ⟨?_,?_⟩
  · induction d generalizing m with
    | zero =>
      rw [pow_zero,mul_one] at h
      have h0 : m = 0 := by unfold R at *; omega
      subst m
      intro i
      simp [cell]
    | succ d ih =>
      rw [pow_succ,←mul_assoc] at h
      have h₁ : m%R=k := by unfold R at *; omega
      have h₂ : m/R+k*R^d=R*(m/R)+k := by unfold R at *; omega
      intro i
      cases i with
      | zero => rw [head,h₁]
      | succ i => rw [tail]; exact ih _ h₂ i
  · induction d generalizing m with
    | zero => intro i hi; omega
    | succ d ih =>
      rw [pow_succ,←mul_assoc] at h
      have h₁ : m%R=k := by unfold R at *; omega
      have h₂ : m/R+k*R^d=R*(m/R)+k := by unfold R at *; omega
      intro i hi
      cases i with
      | zero => rw [head,h₁]
      | succ i => rw [tail]; exact ih _ h₂ i (by omega)

theorem bits {d k m : ℕ} (hm : Mask d k m) (x i t b : ℕ) (hi : i<d)
    (hk : k=2^b-1) (ht : t+b≤16) :
    cell ((x >>> t) &&& m) i = cell x i / 2^t % 2^b := by
  have hd : 2^t*2^b ∣ R := by
    rw [←pow_add, show R=2^16 by decide]
    exact pow_dvd_pow _ ht
  have hx : 2^b ∣ R := by
    rw [show R=2^16 by decide]
    exact pow_dvd_pow _ (show b≤16 by omega)
  have aux (z : ℕ) : z/2^t%2^b=z%R/2^t%2^b := by
    rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd]
  rw [cell_and,hm.full i hi,hk,Nat.and_two_pow_sub_one_eq_mod]
  unfold cell
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.mul_comm (2^t),
    ←Nat.div_div_eq_div_mul,Nat.mod_mod_of_dvd _ hx]
  exact aux _

def foldCell (x m t : ℕ) : ℕ :=
  (x &&& m) + ((x >>> 5) &&& m) + ((x >>> 10) &&& t)

variable {s : Scheme} {x y m t d a b : ℕ}

theorem plus_cell (hx : Small x a) (hy : Small y b) (lim : a+b<R) (i : ℕ) :
    cell (x+y) i=cell x i+cell y i := by
  simpa only [one_mul] using cell_lin 1 hx hy (by rwa [one_mul]) i

theorem foldSmall (hm : Mask d 31 m) (ht : Mask d 63 t) (z : ℕ) :
    Small (foldCell z m t) 125 :=
  sumSmall (sumSmall (small_mask z hm.small) (small_mask (z>>>5) hm.small) (by decide))
    (small_mask (z>>>10) ht.small) (by decide)

theorem fold_mod (hm : Mask d 31 m) (ht : Mask d 63 t) (z i : ℕ) (hi : i<d) :
    cell (foldCell z m t) i % 31 = cell z i % 31 := by
  have first := bits hm z i 0 5 hi (by decide) (by decide)
  rw [Nat.shiftRight_zero, pow_zero, Nat.div_one] at first
  rw [foldCell, plus_cell
    (sumSmall (small_mask z hm.small) (small_mask (z>>>5) hm.small) (by decide))
    (small_mask (z>>>10) ht.small) (by decide),
    plus_cell (small_mask z hm.small) (small_mask (z>>>5) hm.small) (by decide),
    first, bits hm z i 5 5 hi (by decide) (by decide), bits ht z i 10 6 hi (by decide) (by decide)]
  have h : cell z i < 65536 := Nat.mod_lt _ (by decide : 0<R)
  change (cell z i % 32 + cell z i / 32 % 32 + cell z i / 1024 % 64) % 31 = cell z i % 31
  have hd : cell z i / 32 / 32 = cell z i / 1024 := Nat.div_div_eq_div_mul _ _ _
  have hi64 : cell z i / 1024 % 64 = cell z i / 1024 := Nat.mod_eq_of_lt (by omega)
  have eq : cell z i % 32 + cell z i / 32 % 32 + cell z i / 1024 +
      31 * (cell z i / 32 + cell z i / 1024) = cell z i := by
    have e0 := Nat.mod_add_div (cell z i) 32
    have e1 := Nat.mod_add_div (cell z i / 32) 32
    rw [hd] at e1
    omega
  rw [hi64, ←Nat.add_mul_mod_self_left _ 31 (cell z i / 32 + cell z i / 1024), eq]

theorem cast_mod {A : Type} [CommRing A] (hp : ((31:ℕ):A)=0) (z : ℕ) :
    ((z%31:ℕ) : A) = (z:A) := by
  have e := congrArg (fun n : ℕ => (n:A)) (Nat.mod_add_div z 31)
  simpa only [Nat.cast_add,Nat.cast_mul,hp,zero_mul,add_zero] using e

theorem foldZero (p : s.p=31) (hm : Mask (4*s.dim) 31 m)
    (ht : Mask (4*s.dim) 63 t) (hx : Zero s x) : Zero s (foldCell x m t) := by
  intro A _ hp z ho j hj
  rw [←hx hp z ho j hj]
  rw [p] at hp
  unfold fourDot
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [←cast_mod hp, fold_mod hm ht _ _ (by have := i.isLt; omega), cast_mod hp]

abbrev Work (s : Scheme) := List (ℕ × Batch s)

def total (m t : ℕ) : Work s → ℕ
  | [] => 0
  | (c,g)::gs => foldCell (wave c g.values) m t + total m t gs

theorem totalSound (p : s.p=31) (hm : Mask (4*s.dim) 31 m)
    (ht : Mask (4*s.dim) 63 t) (gs : Work s) (lim : gs.length≤520) :
    Small (total m t gs) (gs.length*125) ∧ Zero s (total m t gs) := by
  induction gs with
  | nil =>
    rw [total,List.length_nil,Nat.zero_mul]
    exact ⟨small_zero,zero0 s⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    rw [List.length_cons] at lim
    obtain ⟨hb,hz⟩ := ih (by omega)
    have h : Zero s (wave a b.values) := (waveSound b.valid b.length a).2
    have small := foldSmall hm ht (wave a b.values)
    have ok : 125+gs.length*125<R := by unfold R; omega
    rw [total,List.length_cons,show (gs.length+1)*125=125+gs.length*125 by omega]
    exact ⟨sumSmall small hb ok, sumZero small hb ok (foldZero p hm ht h) hz⟩

#print axioms mask
#print axioms fold_mod
#print axioms foldZero
#print axioms totalSound
end MultiplicationBudget.BReflection.TransferWide.Packet.Four
