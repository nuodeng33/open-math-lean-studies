import ParityCuts
import Mathlib.Tactic.Ring
noncomputable section
namespace MAIS.CoinLine.Parity.Drift
open Finset
variable {J : Type*} {ρ δ B : ℝ}

def Uniform (J : Type*) (ρ δ B c K : ℝ) (d : ℕ) :=
  ∀ R : Finset J, R.card ≤ d → ∀ (t f : ℕ → ℝ) (z : ℕ → J) (m : ℝ) (l r : ℕ),
    l ≤ r → Regular ρ δ B t f z m l r → (∀ i, l ≤ i → i < r → z i ∈ R) →
    c*(t r - t l) - K*m ≤ f r - f l

private theorem uniform_aux (J : Type*) (hp : 0 < ρ) (hd : 0 < δ) (hb : 0 ≤ B) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ δ ∧ ∃ K : ℝ, 0 ≤ K ∧ Uniform J ρ δ B c K n := by
  classical
  induction n with
  | zero =>
    refine ⟨δ,hd,le_rfl,0,le_rfl,?_⟩
    intro R hR t f z m l r h hr hz
    rcases h.eq_or_lt with e|h'
    · rw [e];simp
    · exact False.elim (not_lt_of_ge hR (card_pos.mpr ⟨_,hz l le_rfl h'⟩))
  | succ d ih =>
    obtain ⟨c,hc,hc',K,hK,hu⟩ := ih
    let D := (2*K/c+1)/ρ
    have hD : 0 < D := by unfold D;positivity
    refine ⟨c/2,by positivity,by linarith,(B+c/2)*D,by positivity,?_⟩
    intro R hR t f z m l r hl hh hz
    suffices hmain : ∀ n l r : ℕ, r-l=n → l ≤ r → Regular ρ δ B t f z m l r →
        (∀ i, l ≤ i → i < r → z i ∈ R) →
        c/2*(t r-t l) - (B+c/2)*D*m ≤ f r-f l from hmain _ l r rfl hl hh hz
    intro n
    induction n using Nat.strong_induction_on with
    | h n hind =>
      intro x y hn h hreg hz'
      have hm := hreg.m0
      have h0 := sub_nonneg.mpr (hreg.mono h)
      by_cases ht : t y - t x ≤ D*m
      · linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B+c/2),
          hreg.rough x y le_rfl h le_rfl]
      have hwide : (2*K/c+1)*m < ρ*(t y-t x) := by
        have q := mul_lt_mul_of_pos_left (not_le.mp ht) hp
        rwa [← mul_assoc,show ρ*D = 2*K/c+1 from mul_div_cancel₀ _ hp.ne'] at q
      have hw : m < ρ*(t y-t x) := by
        linarith [show 0 ≤ 2*K/c*m by positivity]
      by_cases good : Rich ρ t z x y
      · linarith [hreg.gain x y le_rfl h le_rfl good,
          mul_le_mul_of_nonneg_right (by linarith : c/2 ≤ δ) h0,
          show 0 ≤ (B+c/2)*D*m by positivity]
      unfold Rich at good
      rw [not_forall] at good
      obtain ⟨i,hi⟩ := good
      rw [_root_.not_imp,_root_.not_imp] at hi
      obtain ⟨hx,hy,hbad⟩ := hi
      have hd' : (R.erase (z i)).card ≤ d := by
        rw [card_erase_of_mem (hz' i hx hy)]; omega
      have hgain (a b : ℕ) (hxa : x ≤ a) (hab : a ≤ b) (hby : b ≤ y)
          (hw' : ρ*(t y-t x)-m ≤ t b-t a) (hmiss : ∀ j, a ≤ j → j < b → z j ≠ z i) :
          c/2*(t b-t a) ≤ f b - f a := by
        have hsmall := hu _ hd' t f z m a b hab (hreg.sub hxa hby) fun j hj hj' =>
          mem_erase.mpr ⟨hmiss j hj hj',hz' j (hxa.trans hj) (hj'.trans_le hby)⟩
        have h3 : 2*K*m < c*(t b-t a) := by
          have ht' : 2*K/c*m < t b-t a := by linarith
          have h4 := mul_lt_mul_of_pos_left ht' hc
          rwa [←mul_assoc,show c*(2*K/c) = 2*K from mul_div_cancel₀ _ hc.ne'] at h4
        linarith
      rcases not_and_or.mp hbad with hL|hR
      · obtain ⟨b,hb1,hb2,hb3,hb4⟩ := cutL hp hreg h hx hy hL
        have hv := hgain x b le_rfl hb1.le hb2 hb3 hb4
        have hu' := hind (y-b) (by omega) b y rfl hb2 (hreg.sub hb1.le le_rfl)
          (fun j hj hj' => hz' j (hb1.le.trans hj) hj')
        linarith
      · obtain ⟨b,hb1,hb2,hb3,hb4⟩ := cutR hp hreg hx hy hR hw
        have hv := hgain b y hb1 hb2.le le_rfl hb3 hb4
        have hu' := hind (b-x) (by omega) x b rfl hb1 (hreg.sub le_rfl hb2.le)
          (fun j hj hj' => hz' j hj (hj'.trans hb2))
        linarith

theorem drift (J : Type*) [Fintype J] (hp : 0 < ρ) (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (t f : ℕ → ℝ) (z : ℕ → J) (m : ℝ) (l r : ℕ), l ≤ r → Regular ρ δ B t f z m l r →
        c*(t r - t l) - K*m ≤ f r - f l := by
  obtain ⟨c,hc,_,K,hK,h⟩ := uniform_aux J hp hd hb (Fintype.card J)
  refine ⟨c,hc,K+1,by positivity,?_⟩
  intro t f z m l r hl hr
  have q := h univ card_univ.le t f z m l r hl hr (fun _ _ _ => mem_univ _)
  linarith [hr.m0]

end MAIS.CoinLine.Parity.Drift
