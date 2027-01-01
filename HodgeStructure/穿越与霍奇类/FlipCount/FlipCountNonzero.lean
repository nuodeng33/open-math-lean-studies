import FlipCountResidue

namespace FlipCount

theorem nonzero_of_residue {a j : ℕ} (ha : a < 149) (hp : a ≠ 0)
    (he : (d j : ZMod 149) = (a:ZMod 149)) : d j ≠ 0 := by
  intro hz
  apply hp
  rw [← ZMod.val_natCast_of_lt ha, ← he, hz]
  simp

theorem pass {m j a b : ℕ} (ha : a < 149) (hb : b < 149)
    (ea : (d j : ZMod 149) = (a:ZMod 149))
    (eb : (d (j+1) : ZMod 149) = (b:ZMod 149))
    (hc : check m j a b = true) (u : ℕ) (hu : u < m) : d (j+u) ≠ 0 := by
  induction m generalizing j a b u with
  | zero => omega
  | succ m ih =>
    obtain ⟨hn,ht⟩ := extract hc
    cases u with
    | zero => exact nonzero_of_residue ha hn ea
    | succ u =>
      rw [show j + (u+1) = j+1+u by omega]
      exact ih hb (smaller j a b) eb (residue ea eb) ht u (by omega)

end FlipCount
