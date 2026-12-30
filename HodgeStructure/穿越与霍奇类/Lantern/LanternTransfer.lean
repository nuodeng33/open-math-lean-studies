import LanternColumn

namespace Lantern

variable {p l : ℕ} {G : Type*} [AddCommGroup G]
variable {T : Fin (width p) → G} {q : ℕ → G}
variable {J : Type*} [Fintype J]

def profile (p : ℕ) (v : J → ℕ) (b : Fin (width p) → ℤ) (i : Fin (width p)) :=
  2*tally v i.val - (Fintype.card J:ℤ) + 2*b i

theorem checks (hp : rangeP p) : 0 < width p := by
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem trivialize (hp : rangeP p) (h : action p T q)
    (hdual : q (vertex p 1 1) + q (mate p) = 0)
    (v : J → ℕ) (hv : ∀ j, (mask p).testBit (v j) = true)
    (b : Fin (width p) → ℤ) (zero : ∀ i, profile p v b i = 0) :
    (∑ j, q (v j)) + ∑ i, b i • T i = 0 := by
  let m : ℤ := (Fintype.card J:ℤ)/2
  apply balance hp h hdual v hv b m
  · have z := zero ⟨0,checks hp⟩
    unfold profile at z
    dsimp only [m]
    omega
  · intro i
    have z := zero i
    unfold profile at z
    dsimp only [m]
    omega

theorem replace (hp : rangeP p) (h : action p T q)
    (hdual : q (vertex p 1 1) + q (mate p) = 0)
    (v : J → ℕ) (hv : ∀ j, (mask p).testBit (v j) = true)
    (b : Fin (width p) → ℤ) (w : Fin l → ℕ) (hw : ∀ j, (mask p).testBit (w j) = true)
    (eq : ∀ i, 2*tally w i.val - (l:ℤ) = profile p v b i) :
    (∑ j, q (v j)) + ∑ i, b i • T i = ∑ j, q (w j) := by
  let r : ℤ := ((Fintype.card J:ℤ) - l)/2
  have odd : (Fintype.card J:ℤ) = l + (r+r) := by
    have t := eq ⟨0,checks hp⟩
    unfold profile at t
    dsimp only [r]
    omega
  have comp : ∀ i, tally v i.val + b i = tally w i.val + r := by
    intro i
    have t := eq i
    unfold profile at t
    omega
  rw [inventory hp h v hv,inventory hp h w hw,Fintype.card_fin,
      add_assoc,←Finset.sum_add_distrib]
  simp only [←add_smul,comp]
  simp only [odd,add_smul,Finset.sum_add_distrib,←Finset.smul_sum]
  have z := congrArg (fun x : G => r • x) (pair hp h hdual)
  simp only [smul_add,smul_zero] at z
  calc
    _ = (l:ℤ) • origin p T q + (∑ i, tally w i.val • T i) +
        (r • origin p T q + r • origin p T q + r • ∑ i, T i) := by abel
    _ = _ := by rw [z,add_zero]

theorem shorten (hp : rangeP p) (hs : p ≤ 13) (h : action p T q)
    (hdual : q (vertex p 1 1) + q (mate p) = 0)
    (v : J → ℕ) (hv : ∀ j, (mask p).testBit (v j) = true)
    (b : Fin (width p) → ℤ)
    (hl : ∀ i, -(l:ℤ) ≤ profile p v b i ∧ profile p v b i ≤ l ∧
      (profile p v b i - l)%2=0) :
    ∃ w : Fin l → ℕ, (∀ j, (mask p).testBit (w j) = true) ∧
      (∑ j, q (v j)) + ∑ i, b i • T i = ∑ j, q (w j) := by
  obtain ⟨w,hw,u⟩ := realize hp hs _ hl
  exact ⟨w,hw,replace hp h hdual v hv b w hw u⟩

end Lantern
