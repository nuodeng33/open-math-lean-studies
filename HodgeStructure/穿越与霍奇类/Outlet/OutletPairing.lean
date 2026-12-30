import OutletClip

namespace RulingTrace
open Finset Equiv
noncomputable section

variable {a b : ℕ}
abbrev Layers (a b : ℕ) := ∀ m r, Sector a b m r

def respects (D : Layers a b) : Prop :=
  ∀ m r, m+2*r = a+2*b → Signed (D m r)

def detected (D : Layers a b) : Prop :=
  ∃ m r, m+2*r = a+2*b ∧ ∃ x y z, D m r x y z ≠ 0

def pairing (s x y x' y' : ℚ) :=
   (x+y)*(x'+y') - 2*((1-s)/2*(x*x'+y*y') + (1+s)/2*(x*y'+y*x'))

theorem one_link (s x y x' y' : ℚ) :
    pairing s x y x' y' = s * ((x-y)*(x'-y')) := by
  unfold pairing
  ring

variable {P : Type*} [Fintype P]

theorem support_form (s : ℚ) (x y x' y' : P → ℚ) :
    ∑ p, pairing s (x p) (y p) (x' p) (y' p) =
      s * ∑ p, (x p - y p) * (x' p - y' p) := by
  simp only [one_link,Finset.mul_sum]

theorem nonzero_self (s : ℚ) (hs : s ≠ 0) (x y : P → ℚ) {p : P} (h : x p ≠ y p) :
    ∑ t, pairing s (x t) (y t) (x t) (y t) ≠ 0 := by
  rw [support_form]
  refine mul_ne_zero hs (ne_of_gt ?_)
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨p,mem_univ _,mul_self_pos.mpr (sub_ne_zero.mpr h)⟩

theorem retrieve {D : Layers a b} (hr : respects D)
    (s : ℚ) (hs : s ≠ 0) (x y : P → ℚ) {p : P} (h : x p ≠ y p)
    (hdec : (∀ m r, m+2*r = a+2*b → D m r = 0) →
       ∑ t, pairing s (x t) (y t) (x t) (y t) = 0) :
    D a b id id id ≠ 0 ∧ ∀ m r, m+2*r = a+2*b → r ≠ b → D m r = 0 := by
  have hv : detected D := by
    by_contra hn
    apply nonzero_self s hs x y h
    apply hdec
    intro m r he
    funext i j k
    by_contra hw
    exact hn ⟨m,r,he,i,j,k,hw⟩
  exact survives D hr hv

theorem strip {D : Layers (a+1) b} (hr : respects D)
    (s : ℚ) (hs : s ≠ 0) (x y : P → ℚ) {p : P} (h : x p ≠ y p)
    (hdec : (∀ m r, m+2*r = a+1+2*b → D m r = 0) →
       ∑ t, pairing s (x t) (y t) (x t) (y t) = 0) :
    ∃ z : ℚ, z ≠ 0 ∧ ∀ w, reduce (D (a+1) b) w = (delta (Equiv.refl _) w : ℚ) * z :=
  ⟨_,(retrieve hr s hs x y h hdec).1,remaining_volume (hr _ _ rfl)⟩

end
end RulingTrace
