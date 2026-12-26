module

public import TensorFrontiers.TR19.Small.Periodic
public import TensorFrontiers.TR19.Pairing

/-! Detecting exact reciprocal squares before constructing the general equation. -/

@[expose] public section
set_option autoImplicit false
open TensorFrontiers.TR19.Small

namespace TensorFrontiers.TR19.Effective

variable {d : ℕ} {n : Fin d → ℕ} {a b c k r : ℕ}

def reciprocal (n : Fin d → ℕ) (r : ℕ) : Prop :=
  0 < r ∧ tau n = 1 / Real.sqrt (r : ℝ)

def triple (a b c : ℕ) : Option ℕ :=
  if a ≤ 8 ∧ applies a b c then
    some (count8 a b c)
  else if b = c ∧ b % 2 = 1 ∧ (hrDim (a-1) ∣ b-1 ∨ hrDim (a-1) ∣ b+1) then
    some (a*(b-1)+1)
  else none

def fourth (a k b c : ℕ) : Option ℕ :=
  if b = c ∧ b % 2 = 1 ∧ (hrDim (k-1) ∣ b-1 ∨ hrDim (k-1) ∣ b+1) then
    some (a*(k*(b-1)+1))
  else none

theorem triple_sound (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (he : triple a b c = some r) : reciprocal ![a,b,c] r := by
  unfold triple at he
  split at he
  · rename_i h
    obtain rfl := Option.some.inj he
    have heq := count8_eq h.1 hbc
    have hp := score_pos (by omega : 0 < a) (by omega : 0 < b) (by omega : 0 < c)
    exact ⟨heq.symm ▸ hp, arithmetic_xor ha hab hbc h.1 h.2⟩
  split at he
  · rename_i h
    obtain ⟨rfl,ho,hh⟩ := h
    obtain rfl := Option.some.inj he
    refine ⟨Nat.succ_pos _,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
    exact tau_odd_of_hrAdmissible _ _ (by omega) (Nat.odd_iff.mpr ho) hh
  contradiction

theorem fourth_sound (ha : 2 ≤ a) (hak : a ≤ k) (hkb : k ≤ b)
    (he : fourth a k b c = some r) : reciprocal ![a,k,b,c] r := by
  unfold fourth at he
  split at he
  · rename_i h
    obtain ⟨rfl,ho,hh⟩ := h
    obtain rfl := Option.some.inj he
    refine ⟨Nat.mul_pos (by omega) (Nat.succ_pos _),?_⟩
    have hb : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (ha.trans (hak.trans hkb))
    rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hb,Nat.cast_one]
    exact tau_odd_pair_of_hrAdmissible _ _ _ (by omega) hak (Nat.odd_iff.mpr ho) hh
  contradiction

def shortcut (n : Fin d → ℕ) : Option ℕ :=
  if h : d = 3 then
    let v : Fin 3 → ℕ := h ▸ n
    triple (v 0) (v 1) (v 2)
  else if h : d = 4 then
    let v : Fin 4 → ℕ := h ▸ n
    fourth (v 0) (v 1) (v 2) (v 3)
  else none

theorem shortcut_sound (hn : ∀ i, 2 ≤ n i) (hm : Monotone n)
    (he : shortcut n = some r) : reciprocal n r := by
  unfold shortcut at he
  split at he
  · rename_i h
    subst d
    have eq : ![n 0,n 1,n 2] = n := by funext i; fin_cases i <;> rfl
    rw [← eq]
    exact triple_sound (hn 0) (hm (by decide)) (hm (by decide)) he
  split at he
  · rename_i h
    subst d
    have eq : ![n 0,n 1,n 2,n 3] = n := by funext i; fin_cases i <;> rfl
    rw [← eq]
    exact fourth_sound (hn 0) (hm (by decide)) (hm (by decide)) he
  contradiction

end TensorFrontiers.TR19.Effective
