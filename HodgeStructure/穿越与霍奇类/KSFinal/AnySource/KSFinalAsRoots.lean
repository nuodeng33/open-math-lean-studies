import KSFinalUsOptimal

namespace KSFinal
namespace AnySource

open HodgeWidth UniversalSource

variable {ι κ α : Type*} {S : Set (Vec ι)}

/-- Each chosen within-block reflection pair attains the specified
maximum positive (even) root value. Half of that value is r. -/
structure Tests (α ι : Type*) where
  l : α → ι
  r : α → ι
  half : α → ℕ
  pos : ∀ a, 0 < half a

namespace Tests

variable (t : Tests α ι)

def Quiet (x : Vec ι) : Prop :=
  ∀ a, 1 < t.half a → x (t.l a) = x (t.r a)

def Integral (x : Vec ι) : Prop :=
  ∀ a, ∃ k : ℤ, x (t.l a) - x (t.r a) = (2 : ℤ) * (t.half a : ℤ) * k

theorem large_zero {i j k : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1)
    {m : ℕ} (hm : 1 < m) (e : i-j = (2 : ℤ)*(m:ℤ)*k) : k = 0 := by
  have h : 2 < 2*(m:ℤ) := by omega
  rcases lt_trichotomy k 0 with l|z|g
  · have le := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega)
      (show 0 ≤ 2*(m:ℤ) by omega)
    omega
  · exact z
  have le := mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
    (show 0 ≤ 2*(m:ℤ) by omega)
  omega

theorem small_step {i j : ℤ} (hi : i = 1 ∨ i = -1) (hj : j = 1 ∨ j = -1)
    {m : ℕ} (hm : 0 < m) (e : 1 < m → i = j) :
    ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (1 < m → k = 0) ∧ i-j = (2 : ℤ)*(m:ℤ)*k := by
  by_cases h : 1 < m
  · exact ⟨0,by decide,by decide,fun _ => rfl,by simp [e h]⟩
  have : m = 1 := by omega
  subst m
  exact ⟨(i-j)/2,by omega,by omega,by omega,by norm_num; omega⟩

theorem quiet_iff {x : Vec ι} (s : x ∈ cube ι) : t.Quiet x ↔ t.Integral x := by
  constructor
  · intro q a
    obtain ⟨k,_,_,_,e⟩ := small_step (s _) (s _) (t.pos a) (q a)
    exact ⟨k,e⟩
  intro h a m
  obtain ⟨k,e⟩ := h a
  rw [large_zero (s _) (s _) m e,mul_zero] at e
  exact sub_eq_zero.mp e

theorem coroot_values {g : ι → κ}
    (b : ∀ a, g (t.l a) = g (t.r a)) {x : Vec ι}
    (h : x ∈ complete S (blocks g)) (q : t.Quiet x) :
    ∃ (y : RatVec ι) (z : α → ℤ), Known S y ∧
      (∀ i j, g i = g j → (x i:ℚ) - x j = y i - y j) ∧
      ∀ a, -1 ≤ z a ∧ z a ≤ 1 ∧ (1 < t.half a → z a = 0) ∧
        y (t.l a) - y (t.r a) = 2*(t.half a:ℚ)*(z a:ℚ) := by
  obtain ⟨s,y,hy,d⟩ := decomposition.mp h
  choose z hz using fun a => small_step (s _) (s _) (t.pos a) (q a)
  refine ⟨y,z,hy,d,fun a => ⟨(hz a).1,(hz a).2.1,(hz a).2.2.1,?_⟩⟩
  rw [← d _ _ (b a)]
  exact_mod_cast (hz a).2.2.2

end Tests

end AnySource
end KSFinal
