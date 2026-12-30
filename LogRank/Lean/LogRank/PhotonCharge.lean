module

public import LogRank.PhotonLinear
public import LogRank.PhotonSeparator

/-! A uniform entropy estimate with a freely chosen threshold on the smaller branch. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable {s θ c e x y g : ℝ}

theorem linear_merge (hs : 0 < s) (ht : 0 < t) (hp : p = s/(s+t))
    (hb : 0 ≤ b) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hl : b * log s ≤ c + 2*log (1/θ)*x)
    (hr : b * log t ≤ c + 2*log (1/θ)*y)
    (hc : p*x + (1-p)*y + b*p*(1-p) ≤ g) :
    b * log (s+t) ≤ (c+b*θ) + 2*log (1/θ)*g := by
  have hw := add_pos hs ht
  have h₀ : 0 < p := hp.trans_gt (div_pos hs hw)
  have h₁ : p < 1 := hp.trans_lt ((div_lt_one hw).mpr (by linarith))
  have h₂ := sub_pos.mpr h₁
  have hq : 1-p = t/(s+t) := by
    rw [hp]
    field_simp
    ring
  have hm := binary_linear_sharp h₀ h₁ hθ hθ'
  have he : log (1/p) = log (s+t)-log s := by
    rw [hp,one_div,inv_div,log_div hw.ne' hs.ne']
  have hf : log (1/(1-p)) = log (s+t)-log t := by
    rw [hq,one_div,inv_div,log_div hw.ne' ht.ne']
  rw [he,hf] at hm
  have hn := log_nonneg ((one_le_div hθ).mpr hθ')
  linarith only [mul_le_mul_of_nonneg_left hl h₀.le,mul_le_mul_of_nonneg_left hr h₂.le,
    mul_le_mul_of_nonneg_left hm hb,mul_le_mul_of_nonneg_left hc hn]

theorem curry [Fintype I] (hz : ∀ x, z x ⬝ᵥ z x = 1) (hq : 0 ≤ q)
    (h : all_splits f z q) (hθ : 0 < θ) (hθ' : θ ≤ 1) (U : Finset Y)
    (ht : T.Nonempty) (hi : separates f T U) :
    q * log T.card ≤ U.card * (q * θ) + 2*log (1/θ) * (-(view z T).val) := by
  induction U using Finset.induction_on generalizing T with
  | empty =>
    have hone : T.card = 1 := le_antisymm
      (card_le_one.mpr (fun i h₁ j h₂ => hi _ h₁ _ h₂ (by simp))) ht.card_pos
    have he := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (log_nonneg ((one_le_div hθ).mpr hθ'))) (val_nonpos hz ht)
    simpa [hone] using he
  | @insert y U hy ih =>
    rw [card_insert_of_notMem hy,Nat.cast_add,Nat.cast_one]
    obtain ⟨i,hi'⟩ := id ht
    let S := T.filter fun j => f j y = f i y
    have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨hi',rfl⟩⟩
    have hl : S ⊆ T := filter_subset _ _
    have lo : ∀ j ∈ S, f j y = f i y := fun _ hj => (mem_filter.mp hj).2
    have up : ∀ j ∈ T \ S, f j y ≠ f i y :=
      fun _ hj he => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,he⟩)
    have restrict {A : Finset X} (ha : A ⊆ T)
        (hc : ∀ j ∈ A, ∀ x ∈ A, f j y = f x y) : separates f A U := by
      intro j hj x hx he
      apply hi j (ha hj) x (ha hx)
      intro w hw
      rcases mem_insert.mp hw with e | hU
      · exact e.symm ▸ hc j hj x hx
      exact he w hU
    have hL := ih hs (restrict hl fun j hj x hx => (lo j hj).trans (lo x hx).symm)
    by_cases hu : (T \ S).Nonempty
    · have hR := ih hu (restrict sdiff_subset (by
        intro j hj x hx
        have h₁ := up j hj
        have h₂ := up x hx
        revert h₁ h₂
        cases f j y <;> cases f x y <;> cases f i y <;> decide))
      have hc : (S.card:ℝ) + (T \ S).card = T.card := by
        rw [add_comm]
        exact_mod_cast card_sdiff_add_card_eq_card hl
      have hfee := h _ _ hl hs hu y _ lo up
      have hp : Share S T = S.card / ((S.card:ℝ) + (T \ S).card) := by rw [hc];rfl
      have hh := linear_merge (card_pos hs) (card_pos hu) hp hq hθ hθ' hL hR
        (show Share S T * (-(view z S).val) +
          (1-Share S T)*(-(view z (T \ S)).val) + q * Share S T * (1-Share S T) ≤
          -(view z T).val from by
          unfold SplitFee at hfee
          dsimp only at hfee
          unfold Share at hfee ⊢
          linarith only [hfee])
      rw [hc] at hh
      rwa [add_mul, one_mul]
    have he : S = T := le_antisymm hl (sdiff_eq_empty_iff_subset.mp
      (not_nonempty_iff_eq_empty.mp hu))
    rw [he] at hL
    linarith only [hL,mul_nonneg hq hθ.le]

theorem linear_cost [Fintype I] [Fintype Y] (hz : ∀ x, z x ⬝ᵥ z x = 1) (hq : 0 ≤ q)
    (h : all_splits f z q) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (ht : T.Nonempty) (hi : Set.InjOn f T) :
    q * log T.card ≤ (commMatrix f).rank * (q * θ) + 2*log (1/θ) * log (Fintype.card I) := by
  obtain ⟨c,hc⟩ := row_separator f
  let U := univ.map c
  have hu : U.card = (commMatrix f).rank := by simp [U,matrix_eq]
  have he : separates f T U := by
    intro i hx j hy ha
    exact hi hx hy ((hc i j).mpr fun k => ha _ (mem_map_of_mem _ (mem_univ k)))
  have hn := log_nonneg ((one_le_div hθ).mpr hθ')
  have hb := curry hz hq h hθ hθ' U ht he
  rw [hu] at hb
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (entropy_cap _
    (trace_one hz ht)) (by positivity)))

end LogRank.Photon
