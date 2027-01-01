import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import NCFactors

namespace NodeCompare
open Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def exactSide (f g : End K V) : Prop :=
  ∀ y, g y = 0 ↔ ∃ x, (f * g) x = 0 ∧ f x = y

variable [FiniteDimensional K V]

noncomputable def rk (f : End K V) : ℕ := finrank K (LinearMap.range f)

theorem complementary {f g : End K V} {c d : ℕ}
    (zero : f * g = 0) (dim : finrank K V = c+d)
    (hf : c ≤ rk f) (hg : d ≤ rk g) :
    LinearMap.range g = LinearMap.ker f ∧
      finrank K (LinearMap.ker f) = d ∧ rk f = c := by
  have sub : LinearMap.range g ≤ LinearMap.ker f := by
    intro v h
    obtain ⟨w,rfl⟩ := LinearMap.mem_range.mp h
    rw [LinearMap.mem_ker]
    change (f*g) w = 0
    rw [zero]
    rfl
  have sum := f.finrank_range_add_finrank_ker
  unfold rk at *
  have e := Submodule.eq_of_le_of_finrank_le sub (by omega)
  rw [e] at hg
  exact ⟨e, by omega, by omega⟩

omit [FiniteDimensional K V] in
theorem onto_side {f g h : End K V} (fg : Commute f g)
    (zero : (f*g) * h = 0)
    (e : LinearMap.range (f*h) = LinearMap.ker g) :
    exactSide f g := by
  intro y
  constructor
  · intro he
    have hin : y ∈ LinearMap.range (f*h) := by rw [e, LinearMap.mem_ker]; exact he
    obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hin
    refine ⟨h x, ?_, rfl⟩
    change (f*g*h) x = 0
    rw [zero]
    rfl
  · rintro ⟨x,hx,rfl⟩
    rw [fg.eq] at hx
    exact hx

def lowerRanks (f g h : End K V) (a q : ℕ) : Prop :=
  (a+1)*q ≤ rk f ∧ (a+1)*q ≤ rk g ∧ a*q ≤ rk (f*g) ∧
               q ≤ rk (g*h) ∧ q ≤ rk (f*h) ∧ 2*q ≤ rk h

def twoSequences (f g : End K V) (q : ℕ) : Prop :=
  finrank K (LinearMap.ker f) = q ∧ finrank K (LinearMap.ker g) = q ∧
  finrank K (LinearMap.ker (f*g)) = 2*q ∧ exactSide f g ∧ exactSide g f

theorem kernel_pair {f g h : End K V} {a q : ℕ} (fg : Commute f g)
    (eq : (f*g) * h = 0) (dim : finrank K V = (a+2)*q)
    (hr : lowerRanks f g h a q) : twoSequences f g q := by
  obtain ⟨hf,hg,hfg,hgh,hfh,hh⟩ := hr
  have d₁ : finrank K V = (a+1)*q + q := by rw [dim, Nat.succ_mul (a+1)]
  have d₂ : finrank K V = a*q + 2*q := by rw [dim, Nat.add_mul]
  have eq' : g*f*h = 0 := by rw [← fg.eq, eq]
  obtain ⟨e₁, kf, _⟩ := complementary (f:=f) (g:=g*h) (by rw [← mul_assoc, eq]) d₁ hf hgh
  obtain ⟨e₂, kg, _⟩ := complementary (f:=g) (g:=f*h) (by rw [← mul_assoc, eq']) d₁ hg hfh
  exact ⟨kf, kg, (complementary eq d₂ hfg hh).2.1, onto_side fg eq e₂,
    onto_side fg.symm eq' e₁⟩


theorem critical {x y s : End K V} {a q : ℕ} (h : Commute x y)
    (hx : Commute x s) (hy : Commute s y) (hs : s^(a+2) = 1)
    (hu : IsUnit (s-1)) (hT : x^(a+2) = 0) (hN : y^(a+2) = 0)
    (dim : finrank K V = (a+2)*q)
    (hr : lowerRanks (x-y) (x-s*y) (secondDiff x y (s*y) (a+2)) a q) :
    twoSequences (x-y) (x-s*y) q ∧ secondDiff x 0 (s*0) (a+2) = x^a := by
  have fg : Commute (x-y) (x-s*y) :=
    ((Commute.refl x).sub_right (hx.mul_right h)).sub_left
      (h.symm.sub_right (hy.symm.mul_right (Commute.refl y)))
  have eq := factor a h hx hy hs hu
  rw [hT, hN, sub_self] at eq
  exact ⟨kernel_pair fg eq dim hr, special x s a⟩

end NodeCompare
