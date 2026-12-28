module

public import LogRank.WitnessWords

/-! Each entry may use a separate finite polynomial, or no certificate.
The feature dimension, scale, and total charge are shared only within
the selected subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def localMask (z : X → Z → ℝ) (t : ℝ) (x : X) (s : X → ℝ) (c : ℝ) :=
  c = 0 ∨ (0 < c ∧ ∃ (d : ℕ) (v : words Z d → ℝ),
    4*c*(v ⬝ᵥ v - 1) ≤ 1 ∧ (features z t x d *ᵥ v) x = 1 ∧
    ∀ j, s j ≠ s x → (features z t x d *ᵥ v) j = 0)

theorem localMask.separates {s : X → ℝ} {x : X} {c : ℝ} (ht : 0 ≤ t)
    (h : localMask z t x s c) : Separates (kernel t z) x s c := by
  rcases h with rfl|⟨hc,d,v,hv,hx,hs⟩
  · exact Separates.baseline (kernel_pos ht z) (g_diag _ _) s
  exact words_separate v ht hc hv hx hs

variable {f : X → Y → Bool} {m R h : ℕ}

def Enough (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ (r g a n d k : ℕ) (l : Fin r ↪ X) (w : Fin g ↪ Y) (z : Fin r → Fin a → ℝ)
    (t : ℝ) (c : Fin g → Fin r → ℝ),
    let s := cuts (fun i j => f (l i) (w j))
    0 < r ∧ 2*k ≤ m ∧ 4*m ≤ g ∧ 0 ≤ t ∧ affordable z (n*t) d ∧
    (∀ j i, localMask z t i (s j) (c j i)) ∧ within s c n k ∧
    8 * (a+1)^d * (16^k*m) ≤ r

omit [Fintype X] [Fintype Y] in
theorem Enough.test (e : Enough f m) : Subtest f m := by
  obtain ⟨r,g,a,n,d,k,l,w,z,t,c,hr,hk,hg,ht,hd,hc,he,hx⟩ := e
  exact ⟨r,g,a,n,d,k,l,w,z,t,c,hr,hk,hg,ht,hd,fun j i => (hc j i).separates ht,he,hx⟩

theorem masked_protocol (hR : 0 < R) (hh : 0 < h) (hf : (bitMatrix f).rank ≤ R)
    (e : ∀ (l : Fin (2^h) → X) (r : Fin (2^h) → Y),
      let g := fun i j => f (l i) (r j)
      Enough g (Grid.side (2*R) h) ∨ Enough (Function.swap g) (Grid.side (2*R) h)) :
    Computes f (height R * (((2+height R)*(16*h)+4)+height R)+4) := by
  apply protocol _ hR hh hf
  intro l r
  exact (e l r).imp Enough.test Enough.test

end LogRank.Angle
