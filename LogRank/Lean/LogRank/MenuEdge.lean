module

public import LogRank.EdgeScores

/-! A menu for each color gives an edge for every weight,
without a hypothesis on the maximum density. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {n B h : ℕ}

def reward (B : ℕ) (f : X → Y → Bool) (b : Bool) (w : X → Y → ℝ)
    (x : X) (y : Y) := w x y * (if f x y = b then (B:ℝ) else -(B+1:ℝ))

theorem vote_box (B : ℕ) (f : X → Y → Bool) (b : Bool)
    (S : Finset X) (T : Finset Y) (w : X → Y → ℝ) :
    box (reward B f b w) S T = mass (w * vote B f b S T) := by
  classical
  have he (x y) : (w * vote B f b S T) x y =
      if x ∈ S then (if y ∈ T then reward B f b w x y else 0) else 0 := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ T <;>
      simp [mask,vote,reward,hx,hy]
  have hi (x) : ∑ y, (w * vote B f b S T) x y =
      if x ∈ S then ∑ y ∈ T, reward B f b w x y else 0 := by
    simp_rw [he]
    by_cases hx : x ∈ S
    · simp only [ite_eq_left hx,← sum_filter]
      simp
    simp [hx]
  unfold mass box
  simp_rw [hi]
  rw [← sum_filter]
  simp

theorem edge_of_menus (hm : ∀ b, MenuBound f b (2^n))
    (hb : 1 ≤ B) (hh : n+1 ≤ h) (C : ℝ) : Edge f B h C := by
  intro w hw _
  choose G hc hp hz using fun b =>
    score_of_cover ((covers_iff_menu f b (Nat.two_pow_pos _)).mpr (hm b))
  let z (b : Bool) := G b * reward B f b w
  have hy (b : Bool) (x y) (he : f x y = b) : w x y ≤ z b x y := by
    have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
    have ht : w x y ≤ w x y * (B:ℝ) :=
      le_mul_of_one_le_right (hw _ _) hB
    simp only [z,Pi.mul_apply,reward,ite_eq_left he]
    exact ht.trans (le_mul_of_one_le_left ((hw _ _).trans ht) (hp _ _ _ he))
  have hn (b : Bool) (x y) (he : f x y ≠ b) : z b x y = 0 := by
    simp only [z,Pi.mul_apply,hz b _ _ he,zero_mul]
  have he : mass w ≤ mass (z false) + mass (z true) := by
    unfold mass
    rw [← box_add]
    apply mass_mono
    intro x y
    rw [Pi.add_apply,Pi.add_apply]
    cases hx : f x y
    · rw [hn true _ _ (by simp [hx]),add_zero]
      exact hy false _ _ hx
    rw [hn false _ _ (by simp [hx]),zero_add]
    exact hy true _ _ hx
  have hs : ∃ b, mass w ≤ 2 * mass (z b) := by
    rcases le_total (mass (z false)) (mass (z true)) with hl|hl
    · exact ⟨true, by linarith⟩
    exact ⟨false,by linarith⟩
  obtain ⟨b,hs⟩ := hs
  obtain ⟨S,T,hx⟩ := (hc b).extract (reward B f b w)
  refine ⟨b,S,T,?_⟩
  rw [vote_box] at hx
  push_cast at hx
  have h' : mass w ≤ (2:ℝ)^(n+1)*mass (w * vote B f b S T) := by
    rw [pow_succ',mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hx (by norm_num))
  have hp' := nonneg_of_mul_nonneg_right ((mass_nonneg hw).trans h') (by positivity)
  exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh) hp')

end LogRank.Positive
