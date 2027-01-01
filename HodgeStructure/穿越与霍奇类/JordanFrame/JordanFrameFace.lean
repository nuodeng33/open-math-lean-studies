import JordanFrameActive

namespace JordanFrame

abbrev Pair := ℕ × ℕ

def scoring (m d : ℕ) (x : Pair) : ℤ := (x.2-(d:ℤ)*x.1)*m-x.1

variable {m d k : ℕ} {x y : Pair} {R : Type*} [CommRing R]

theorem plus_score (x y : Pair) :
    scoring m d (x+y) = scoring m d x + scoring m d y := by
  simp only [scoring, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  ring

theorem separates (hx : x.1<m) (hy : y.1<m) (he : scoring m d x = scoring m d y) :
    x=y := by
  let f := fun x : Pair => ((x.2:ℤ)-(d:ℤ)*x.1)
  have h : f x*(m:ℤ)-x.1=f y*(m:ℤ)-y.1 := he
  have hf : f x=f y := by
    rcases lt_trichotomy (f x) (f y) with h₀|h₀|h₀
    · have h₁ : (f x+1)*(m:ℤ) ≤ f y*m :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [add_mul,one_mul] at h₁
      omega
    · exact h₀
    · have h₁ : (f y+1)*(m:ℤ) ≤ f x*m :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      rw [add_mul,one_mul] at h₁
      omega
  rw [hf] at h
  have e : x.1=y.1 := by omega
  dsimp [f] at hf
  rw [e] at hf
  exact Prod.ext e (by omega)

theorem high (h : 0<scoring m d x) : d*x.1 < x.2 := by
  by_contra! he
  have a : (x.2:ℤ)-(d:ℤ)*x.1 ≤ 0 := by
    rw [← Nat.cast_mul]
    omega
  have b := mul_nonpos_of_nonpos_of_nonneg a (Nat.cast_nonneg (α:=ℤ) m)
  unfold scoring at h
  omega

theorem exposed (hx : d*x.1 < x.2) (ht : x.1<m) : 0 < scoring m d x := by
  unfold scoring
  rw [← Nat.cast_mul]
  nlinarith [show (1:ℤ) ≤ x.2-((d*x.1:ℕ):ℤ) by omega]

theorem steep (hx : d*x.1<x.2) (hk : x.2 ≤ k*d) : x.1<k := by
  by_contra! hn
  nlinarith [Nat.mul_le_mul_left d hn]

structure FiniteWord (m b : ℕ) (u : Finset Pair) (f : Pair → R) : Prop where
  const : (0,0) ∈ u
  ok : ∀ x ∈ u, x.1<m ∧ x.2≤b ∧ (x.1=0 → x.2=0) ∧ f x ≠ 0

end JordanFrame
