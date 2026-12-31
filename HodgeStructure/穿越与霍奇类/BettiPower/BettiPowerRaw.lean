import BettiPowerFull
noncomputable section
namespace BettiPower
open Real

variable {I J : Type*} [Fintype I] [Fintype J] (F : J → I → ℝ)


def Attain (F : J → I → ℝ) (i : I) (t u : ℝ) : Prop :=
  ∃ (q : I → ℤ), 0 < q i ∧ Budget q t (dim J) ∧
       ∃ p, ∀ j, |gap F q p j| / (q i : ℝ) < exp u

theorem sign_choice {q : I → ℤ} {p : J → ℤ} {u z t : ℝ} {i : I}
    (hb : Budget q t (dim J)) (hx : exp z < |(q i : ℝ)|)
    (hp : ∀ j, |gap F q p j| < exp u) :
    ∃ (q' : I → ℤ), 0 < q' i ∧ exp z < (q' i : ℝ) ∧ Budget q' t (dim J) ∧
        ∃ p', ∀ j, |gap F q' p' j| < exp u := by
  by_cases a : (0:ℝ) < q i
  · rw [abs_of_pos a] at hx
    exact ⟨q, by exact_mod_cast a,hx,hb,p,hp⟩
  · have h0 : (q i : ℝ) ≤ 0 := le_of_not_gt a
    rw [abs_of_nonpos h0] at hx
    have hpos : (0:ℝ) < ((-q) i : ℝ) := by simpa using (exp_pos z).trans hx
    refine ⟨-q,by exact_mod_cast hpos,by simpa using hx,?_, -p,?_⟩
    · intro j
      simpa only [Pi.neg_apply,Int.cast_neg,abs_neg] using hb j
    · intro j
      rw [mirror,abs_neg]
      exact hp j

theorem combine {q : I → ℤ} {p : J → ℤ} {u z t : ℝ} {i : I}
    (hb : Budget q t (dim J)) (hx : exp z < |(q i : ℝ)|)
    (hp : ∀ j, |gap F q p j| < exp u) : Attain F i t (u-z) := by
  obtain ⟨q',hpos,hq,hb',p',hp'⟩ := sign_choice F hb hx hp
  refine ⟨q',hpos,hb',p',?_⟩
  intro j
  rw [exp_sub]
  exact (div_lt_div_of_pos_right (hp' j) ((exp_pos _).trans hq)).trans_le
    (div_le_div_of_nonneg_left (exp_pos u).le (exp_pos z) hq.le)

theorem attain_mono {u z t : ℝ} {i : I} (h : Attain F i t u) (hz : u ≤ z) :
    Attain F i t z := by
  obtain ⟨q,hq,hb,p,hp⟩ := h
  exact ⟨q,hq,hb,p,fun j => (hp j).trans_le (exp_le_exp.mpr hz)⟩

variable [Nonempty I] [Nonempty J]
theorem large_denominator (hf : Strong F) (i : I) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t > T, Attain F i t (1-dim I*t-(dim J-ε)*t) := by
  obtain ⟨T,hT,h⟩ := saturation F hf he
  refine ⟨T,hT,?_⟩
  intro t ht
  obtain ⟨q,hq,hb,p,hp⟩ := small F t (hT.trans ht.le)
  have hi := (h t ht q hq hb p (fun j => (hp j).le)).1 i
  exact combine F hb hi hp

end BettiPower
