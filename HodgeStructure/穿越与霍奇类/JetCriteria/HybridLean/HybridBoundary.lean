import Mathlib.Tactic.Ring

namespace CompactBoundary

variable {R : Type*} [CommRing R]

def kernel (x h : R) : ℕ → R
  | 0 => 0
  | n+1 => h ^ n + x * kernel x h n

theorem split (x h : R) (a b : ℕ) :
    kernel x h (a + b) = h ^ b * kernel x h a + x ^ a * kernel x h b := by
  induction a with
  | zero => simp [kernel]
  | succ a ih =>
    simp only [Nat.succ_add, kernel, ih, pow_succ, pow_add]
    ring

theorem telescope (x h : R) (m : ℕ) :
    (h - x) * kernel x h m = h ^ m - x ^ m := by
  induction m with
  | zero => simp [kernel]
  | succ m ih =>
    rw [kernel, pow_succ, pow_succ]
    calc
      _ = (h-x) * h^m + x*((h-x) * kernel x h m) := by ring
      _ = _ := by rw [ih]; ring

theorem pushforward_input (l h : R) (m : ℕ) (hl : l^m=0) :
    (h+l) * kernel (-l) h m = h^m := by
  have hx : (-l)^m = 0 := by rw [neg_pow,hl,mul_zero]
  simpa only [sub_neg_eq_add, hx, sub_zero] using telescope (-l) h m

theorem trim (x h β : R) (c q t : ℕ)
    (hh : h^(q+1+t) = 0) (hx : x^(c+(q+1)) * β = 0) :
    kernel x h (c+(q+1+t)) * β =
        h^t * x^c * β * kernel x h (q+1) := by
  rw [split x h c (q+1+t), hh,zero_mul,zero_add,split x h (q+1) t]
  calc
    _ = h^t * x^c * β * kernel x h (q+1) +
        (x^(c+(q+1))*β)*kernel x h t := by rw [pow_add x c];ring
    _ = _ := by rw [hx,zero_mul,add_zero]

theorem boundary (l h β : R) (m v c s : ℕ) (hc : 1 ≤ c) (hcs : c+s=m)
    (hcv : c ≤ v) (hvm : v<m)
    (hh : h^(s+1)=0) (hl : l^(v+1)*β=0) :
    let q := v+1-c
    let θ := h^(s-q) * (-l)^(c-1) * β * kernel (-l) h (q+1)
    kernel (-l) h m * β = θ ∧ (h+l)*θ=0 := by
  let q := v+1-c
  have he : q+1+(s-q) = s+1 := by unfold q;omega
  have hf : c-1+(q+1) = v+1 := by unfold q;omega
  have hg : c-1+(q+1+(s-q)) = m := by omega
  have hz : (-l)^(c-1+(q+1))*β = 0 := by
    rw [hf,neg_pow,mul_assoc,hl,mul_zero]
  have eq := trim (-l) h β (c-1) q (s-q) (he.symm ▸ hh) hz
  rw [hg] at eq
  refine ⟨eq,?_⟩
  change (h+l)*(h^(s-q)*(-l)^(c-1)*β*kernel (-l) h (q+1))=0
  have htel := telescope (-l) h (q+1)
  rw [sub_neg_eq_add] at htel
  calc
    _ = h^(s-q)*(-l)^(c-1)*β*((h+l)*kernel (-l) h (q+1)) := by ring
    _ = h^(q+1+(s-q))*(-l)^(c-1)*β - h^(s-q)*((-l)^(c-1+(q+1))*β) := by
        rw [htel,pow_add h (q+1),pow_add (-l) (c-1)];ring
    _ = 0 := by rw [he,hh,hz];simp

end CompactBoundary
