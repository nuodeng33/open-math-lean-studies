import RealInterp
open Finset Polynomial
open scoped Classical
noncomputable section
namespace OrderWindow

variable {S : Finset ℝ} {T : Finset ℕ}

/-- Equal readings determine all weights by duality with sparse interpolation. -/
theorem sample_recover (hc : T.card = S.card) (h : Separates S T)
    (u v : ℝ → ℝ)
    (he : ∀ k ∈ T, (∑ x ∈ S, u x * x^k) = ∑ x ∈ S, v x * x^k) :
    ∀ x ∈ S, u x = v x := by
  intro a ha
  obtain ⟨w,hw⟩ := interpolate_set hc h (fun y => if y = a then 1 else 0)
  have block (f : ℝ → ℝ) :
      (∑ k ∈ T, w k * (∑ x ∈ S, f x * x^k)) = f a := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ x ∈ S, f x * (if x = a then (1:ℝ) else 0) := by
        refine sum_congr rfl fun x hx => ?_
        rw [← hw x hx,mul_sum]
        exact sum_congr rfl fun k _ => by ring
      _ = f a := by simp [ha]
  exact (block u).symm.trans ((sum_congr rfl fun k hk => by rw [he k hk]).trans (block v))

/-- Arbitrarily large gaps are permitted if all frequencies are positive. -/
theorem positive_recover (hc : T.card = S.card) (hpos : ∀ x ∈ S, 0 < x)
    (u v : ℝ → ℝ)
    (he : ∀ k ∈ T, (∑ x ∈ S, u x * x^k) = ∑ x ∈ S, v x * x^k) :
    ∀ x ∈ S, u x = v x :=
  sample_recover hc (positive_separates S T hpos hc.le) u v he

/-- Arbitrary nonzero real frequencies and arbitrary odd successive gaps. -/
theorem alternating_recover (hc : T.card = S.card) (h0 : (0:ℝ) ∉ S) (ht : Alternates T)
    (u v : ℝ → ℝ)
    (he : ∀ k ∈ T, (∑ x ∈ S, u x * x^k) = ∑ x ∈ S, v x * x^k) :
    ∀ x ∈ S, u x = v x :=
  sample_recover hc (alternating_separates h0 ht hc.le) u v he

theorem disj_recover (hc : T.card = S.card) (h0 : (0:ℝ) ∉ S)
    (h : Alternates T ∨ ∀ x ∈ S, 0 < x)
    (u v : ℝ → ℝ)
    (he : ∀ k ∈ T, (∑ x ∈ S, u x * x^k) = ∑ x ∈ S, v x * x^k) :
    ∀ x ∈ S, u x = v x :=
  h.elim (fun ht => alternating_recover hc h0 ht u v he)
    (fun hp => positive_recover hc hp u v he)

/-- A scalar reading at a signed nonzero frequency can carry a complex amplitude. -/
theorem sample_visible_re {I : Type} [Fintype I] (a : I → ℝ)
    (hn : ∀ i, a i ≠ 0) (hi : Function.Injective a)
    (hc : T.card = Fintype.card I) (h : Alternates T ∨ ∀ i, 0 < a i) (w : I → ℂ)
    (hz : ∀ k ∈ T, (∑ i, w i * (a i : ℂ)^k) = 0) (i : I) :
    (w i).re = 0 := by
  have : Nonempty I := ⟨i⟩
  let S := univ.image a
  have h0 : (0:ℝ) ∉ S := fun h => by
    obtain ⟨i,_,hh⟩ := mem_image.mp h
    exact hn i hh
  have hc' : T.card = S.card := by rw [show S = _ from rfl,card_image_of_injective _ hi, card_univ,hc]
  have h' : Alternates T ∨ ∀ x ∈ S, 0 < x := h.imp_right fun hp x hx => by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hp i
  let u := fun x : ℝ => (w (Function.invFun a x)).re
  have hu (l : I) : u (a l) = (w l).re := by simp [u, Function.leftInverse_invFun hi l]
  have he : ∀ k ∈ T, (∑ x ∈ S, u x * x^k) = ∑ x ∈ S, (0:ℝ) * x^k := by
    intro k hk
    unfold S
    rw [sum_image hi.injOn]
    have hr := congrArg Complex.re (hz k hk)
    simp only [Complex.re_sum, ← Complex.ofReal_pow, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im,mul_zero,sub_zero,Complex.zero_re] at hr
    simpa only [hu, zero_mul,sum_const_zero] using hr
  rw [← hu i]
  exact disj_recover hc' h0 h' u (fun _ => 0) he _ (mem_image_of_mem a (mem_univ _))

theorem sample_visible {I : Type} [Fintype I] (a : I → ℝ)
    (hn : ∀ i, a i ≠ 0) (hi : Function.Injective a)
    (hc : T.card = Fintype.card I) (h : Alternates T ∨ ∀ i, 0 < a i) (w : I → ℂ)
    (hz : ∀ k ∈ T, (∑ i, w i * (a i : ℂ)^k) = 0) (i : I) : w i = 0 := by
  have hz' : ∀ k ∈ T, (∑ i, Complex.I * w i * (a i : ℂ)^k) = 0 := by
    intro k hk
    simp_rw [mul_assoc,← mul_sum, hz k hk,mul_zero]
  apply Complex.ext
  · exact sample_visible_re a hn hi hc h w hz i
  simpa using sample_visible_re a hn hi hc h (fun j => Complex.I * w j) hz' i

end OrderWindow
end
