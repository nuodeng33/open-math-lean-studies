import OutletSwap

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {a b m r : ℕ}

abbrev Sector (a b m r : ℕ) :=
  (Fin m → Fin a) → (Fin r → Fin b) → (Fin r → Fin b) → ℚ

def Signed (c : Sector a b m r) :=
    (∀ y z, ChangesSign (fun x => c x y z)) ∧
    (∀ x z, ChangesSign (fun y => c x y z)) ∧
    (∀ x y, ChangesSign (fun z => c x y z))

variable {c : Sector a b m r}

theorem full_sizes (hs : Signed c) (n : m+2*r = a+2*b) {x y z}
    (h : c x y z ≠ 0) : m = a ∧ r = b := by
  have ha := fit (hs.1 y z) (w := x) h
  have hb := fit (hs.2.1 x z) (w := y) h
  rw [Fintype.card_fin,Fintype.card_fin] at ha hb
  omega

theorem sector_zero (hs : Signed c) (n : m+2*r = a+2*b) (hr : r ≠ b) : c = 0 := by
  funext x y z
  by_contra bad
  exact hr (full_sizes hs n (x := x) (y := y) (z := z) bad).2

theorem top_sector {c : Sector a b a b} (hs : Signed c)
    (x : Fin a → Fin a) (y z : Fin b → Fin b) :
    c x y z = (delta (Equiv.refl _) x : ℚ) * delta (Equiv.refl _) y *
        delta (Equiv.refl _) z * c id id id := by
  have hx := top_word (hs.1 y z) (Equiv.refl _) x
  have hy := top_word (hs.2.1 id z) (Equiv.refl _) y
  have hz := top_word (hs.2.2 id id) (Equiv.refl _) z
  simp only [Equiv.coe_refl] at hx hy hz
  rw [hx,hy,hz]
  ring

theorem top_nonzero {c : Sector a b a b} (hs : Signed c) {x y z}
    (h : c x y z ≠ 0) : c id id id ≠ 0 := by
  intro h0
  exact h (by rw [top_sector hs,h0,mul_zero])

theorem survives (D : ∀ m r, Sector a b m r)
    (hs : ∀ m r, m+2*r = a+2*b → Signed (D m r))
    (h : ∃ m r, m+2*r = a+2*b ∧ ∃ x y z, D m r x y z ≠ 0) :
    D a b id id id ≠ 0 ∧ ∀ m r, m+2*r = a+2*b → r ≠ b → D m r = 0 := by
  obtain ⟨m,r,hsize,x,y,z,hxyz⟩ := h
  obtain ⟨rfl,rfl⟩ := full_sizes (hs m r hsize) hsize hxyz
  exact ⟨top_nonzero (hs _ _ rfl) hxyz,fun _ _ hn => sector_zero (hs _ _ hn) hn⟩

end
end RulingTrace
