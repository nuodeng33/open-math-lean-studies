module

public import TensorFrontiers.TR19.FourExact
public import TensorFrontiers.TR19.Effective.Shortcut

/-! Certified lookups in the exceptional part of the four-way table.
Each entry has an independent upper bound in addition to the integral witness. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Effective

def fourSpecial (n : Fin 4 → ℕ) : Option ℕ :=
  if n = ![2,3,5,7] then some 29 else
  if n = ![3,3,5,6] then some 41 else
  if n = ![3,3,5,7] then some 43 else
  if n = ![3,3,6,6] then some 46 else
  if n = ![3,3,6,7] then some 50 else
  if n = ![5,5,6,7] then some 134 else
  none

theorem fourSpecial_sound (n : Fin 4 → ℕ) {r : ℕ} (h : fourSpecial n = some r) :
    reciprocal n r := by
  unfold fourSpecial at h
  split at h
  · rename_i he
    subst n
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by simpa using FourMixed.two⟩
  split at h
  · rename_i he
    subst n
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by simpa using FourMixed.paired_five⟩
  split at h
  · rename_i he
    subst n
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by simpa using FourMixed.three⟩
  split at h
  · rename_i he
    subst n
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by simpa using FourPfaffian.square⟩
  split at h
  · rename_i he
    subst n
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by simpa using FourMixed.paired_six⟩
  split at h
  · rename_i he
    subst n
    obtain rfl := Option.some.inj h
    exact ⟨by decide,by simpa using FourMixed.quad⟩
  contradiction

def extra {d : ℕ} (n : Fin d → ℕ) : Option ℕ :=
  if h : d = 4 then fourSpecial (h ▸ n) else none

theorem extra_sound {d : ℕ} (n : Fin d → ℕ) {r : ℕ} (h : extra n = some r) :
    reciprocal n r := by
  unfold extra at h
  split at h
  · subst d
    exact fourSpecial_sound n h
  contradiction

end TensorFrontiers.TR19.Effective
