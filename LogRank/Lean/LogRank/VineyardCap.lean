module

public import LogRank.MatrixShrink

/-! Concentration of a finite cloud in every direction after one restriction,
and removal of the center under a second-moment bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open scoped Classical
open Finset Matrix Real Compression
variable {X I : Type} [Fintype I] {ρ δ r : ℝ} {n : ℕ}

private theorem cap_side (u : X → I → ℝ) (S : Finset X) (c v : I → ℝ)
    (hv : en v ≤ 1)
    (hb : δ * S.card < ((S.filter fun x => ρ < |(u x - c) ⬝ᵥ v|).card : ℝ)) :
    ∃ w : I → ℝ, en w ≤ 1 ∧
      δ * S.card < 2 * ((S.filter fun x => ρ < (u x - c) ⬝ᵥ w).card : ℝ) := by
  let A := fun w : I → ℝ => S.filter fun x => ρ < (u x - c) ⬝ᵥ w
  have hsub : (S.filter fun x => ρ < |(u x - c) ⬝ᵥ v|) ⊆ A v ∪ A (-v) := by
    intro x hx
    obtain ⟨hx,ht⟩ := mem_filter.mp hx
    rcases lt_abs.mp ht with ht | ht
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ht⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,by rwa [dotProduct_neg]⟩)
  have hsum : δ * S.card < ((A v).card : ℝ) + (A (-v)).card :=
    hb.trans_le (by exact_mod_cast (card_le_card hsub).trans (card_union_le _ _))
  by_cases h : δ * S.card < 2 * ((A v).card : ℝ)
  · exact ⟨v,hv,h⟩
  refine ⟨-v,by simpa only [en,neg_dotProduct,dotProduct_neg,neg_neg] using hv,?_⟩
  change δ * S.card < 2 * ((A (-v)).card : ℝ)
  linarith only [h,hsum]

private theorem cap_move (u c w : I → ℝ) (hρ : 0 < ρ)
    (hw : en w ≤ 1) (h : ρ < (u - c) ⬝ᵥ w) :
    en (u - (c + ρ • w)) < en (u - c) - ρ ^ 2 := by
  rw [← sub_sub,en_sub,dotProduct_smul,smul_eq_mul]
  have he : en (ρ • w) = ρ ^ 2 * en w := by
    rw [en,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,en]
    ring
  rw [he]
  linarith only [mul_lt_mul_of_pos_left h hρ,mul_le_mul_of_nonneg_left hw (sq_nonneg ρ)]

private theorem cap_aux (u : X → I → ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) (hs : δ ≤ 1/2)
    (n : ℕ) (S : Finset X) (c : I → ℝ) (hS : S.Nonempty)
    (hb : ∀ x ∈ S, en (u x - c) ≤ (n : ℝ) * ρ ^ 2) :
    ∃ (T : Finset X) (b : I → ℝ), T.Nonempty ∧
      (S.card : ℝ) ≤ (2/δ)^n * T.card ∧ ∀ v, en v ≤ 1 →
        ((T.filter fun x => ρ < |(u x - b) ⬝ᵥ v|).card : ℝ) ≤ δ * T.card := by
  induction n generalizing S c with
  | zero =>
    refine ⟨S,c,hS,by simp,?_⟩
    intro v hv
    by_contra! h
    obtain ⟨w,hw,ht⟩ := cap_side u S c v hv h
    have hn : 0 < ((S.filter fun x => ρ < (u x - c) ⬝ᵥ w).card : ℝ) := by
      linarith only [ht,show 0 ≤ δ * S.card by positivity]
    obtain ⟨x,hx⟩ := card_pos.mp (by exact_mod_cast hn :
      0 < (S.filter fun x => ρ < (u x - c) ⬝ᵥ w).card)
    obtain ⟨hx,hl⟩ := mem_filter.mp hx
    have hh := hb x hx
    rw [Nat.cast_zero,zero_mul] at hh
    linarith only [cap_move (u x) c w hρ hw hl,hh,en_nn (u x - (c + ρ • w)),sq_nonneg ρ]
  | succ n ih =>
    by_cases h : ∀ v, en v ≤ 1 →
        ((S.filter fun x => ρ < |(u x - c) ⬝ᵥ v|).card : ℝ) ≤ δ * S.card
    · exact ⟨S,c,hS,le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ ((one_le_div hδ).mpr (by linarith only [hs]))),h⟩
    push Not at h
    obtain ⟨v,hv,h⟩ := h
    obtain ⟨w,hw,ht⟩ := cap_side u S c v hv h
    let A := S.filter fun x => ρ < (u x - c) ⬝ᵥ w
    have ha : δ * S.card < 2 * (A.card : ℝ) := ht
    have hn : 0 < (A.card : ℝ) := by
      linarith only [ha,show 0 ≤ δ * S.card by positivity]
    have hb' : ∀ x ∈ A, en (u x - (c + ρ • w)) ≤ (n : ℝ) * ρ ^ 2 := by
      intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      have hh := hb x hx
      rw [Nat.cast_succ] at hh
      linarith only [hh,cap_move (u x) c w hρ hw hl]
    obtain ⟨T,b,hT,hc,hh⟩ :=
      ih A (c + ρ • w) (card_pos.mp (by exact_mod_cast hn)) hb'
    refine ⟨T,b,hT,?_,hh⟩
    calc
      (S.card : ℝ) ≤ 2 * A.card / δ :=
        (le_div_iff₀ hδ).mpr (by rw [mul_comm]; exact ha.le)
      _ = (2/δ) * A.card := by ring
      _ ≤ (2/δ) * ((2/δ)^n * T.card) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (2/δ)^(n+1) * T.card := by rw [pow_succ']; ring

variable [Fintype X]

/-- A single subset and center work for every unit direction. -/
theorem cap [Nonempty X] (u : X → I → ℝ) (hu : ∀ x, en (u x) ≤ 1)
    (hρ : 0 < ρ) (hδ : 0 < δ) (hs : δ ≤ 1/2) (hn : 1 ≤ (n : ℝ) * ρ ^ 2) :
    ∃ (S : Finset X) (c : I → ℝ), S.Nonempty ∧
      (Fintype.card X : ℝ) ≤ (2/δ)^n * S.card ∧ ∀ v, en v ≤ 1 →
        ((univ.filter fun i : ↥S => ρ < |(u i - c) ⬝ᵥ v|).card : ℝ) ≤ δ * S.card := by
  obtain ⟨S,c,hS,h,hc⟩ := cap_aux u hρ hδ hs n univ 0 univ_nonempty
    (fun x _ => by rw [sub_zero]; exact (hu x).trans hn)
  rw [card_univ] at h
  refine ⟨S,c,hS,h,fun v hv => ?_⟩
  have he : (univ.filter fun i : ↥S => ρ < |(u i - c) ⬝ᵥ v|).card =
      (S.filter fun i => ρ < |(u i - c) ⬝ᵥ v|).card := by
    apply card_bij (fun a _ => a.val)
    · intro a ha
      exact mem_filter.mpr ⟨a.property,(mem_filter.mp ha).2⟩
    · intro a _ b _ hh
      exact Subtype.ext hh
    · intro a ha
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      exact ⟨⟨a,ha⟩,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  rw [he]
  exact hc v hv

/-- The second moment bounds the projected center. Thus the same exceptional
fraction works after projection, with threshold enlarged by a factor of three. -/
theorem cap_after (u : X → I → ℝ) (c : I → ℝ) (P : Matrix I I ℝ)
    (hp : Pᵀ = P) (hc : ∀ v, en (P *ᵥ v) ≤ en v)
    (hρ : 0 < ρ) (hs : δ ≤ 1/2) (hr : 4 ≤ r * ρ^2)
    (hw : ∀ v, r * (∑ x, ((P *ᵥ u x) ⬝ᵥ v)^2) ≤ (Fintype.card X : ℝ) * en v)
    (hu : ∀ v, en v ≤ 1 →
      ((univ.filter fun i => ρ < |(u i - c) ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X) :
    ∀ v, en v ≤ 1 →
      ((univ.filter fun i => 3*ρ < |(P *ᵥ u i) ⬝ᵥ v|).card : ℝ) ≤ δ * Fintype.card X := by
  intro v hv
  by_cases hx : Fintype.card X = 0
  · have h := card_le_univ (univ.filter fun i => 3*ρ < |(P *ᵥ u i) ⬝ᵥ v|)
    rw [hx] at h
    rw [hx,Nat.cast_zero,mul_zero]
    exact_mod_cast h
  have hX : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hr' : 0 ≤ r := by
    by_contra! h
    linarith only [hr,mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg ρ)]
  let z := fun x => (P *ᵥ u x) ⬝ᵥ v
  let a := c ⬝ᵥ (P *ᵥ v)
  have he (x : X) : (u x - c) ⬝ᵥ (P *ᵥ v) = z x - a := by
    rw [sub_dotProduct,Compression.adjoint,hp]
  have hbad := hu (P *ᵥ v) ((hc v).trans hv)
  simp only [he] at hbad
  have ha : |a| ≤ 2*ρ := by
    by_contra! h
    let G := univ.filter fun i => ¬ ρ < |z i - a|
    have hsum : ((univ.filter fun i => ρ < |z i - a|).card : ℝ) + G.card = Fintype.card X := by
      rw [← Nat.cast_add]
      congr 1
      exact (card_filter_add_card_filter_not (s := univ) (fun i => ρ < |z i - a|)).trans
        card_univ
    have hg : (Fintype.card X : ℝ) ≤ 2 * G.card := by
      linarith only [hsum,hbad,mul_le_mul_of_nonneg_right hs hX.le]
    have hl : (G.card : ℝ) * 4 ≤ Fintype.card X := by
      calc
        (G.card : ℝ) * 4 = ∑ _x ∈ G, (4 : ℝ) := by rw [sum_const,nsmul_eq_mul]
        _ ≤ ∑ x ∈ G, r * (z x)^2 := by
          apply sum_le_sum
          intro x hx
          have hh := abs_le.mp (le_of_not_gt (mem_filter.mp hx).2)
          have hz : ρ ≤ |z x| := by
            by_contra! hk
            obtain ⟨hl,hu⟩ := abs_lt.mp hk
            apply h.not_ge
            exact abs_le.mpr ⟨by linarith only [hh.2,hl],by linarith only [hh.1,hu]⟩
          have hsq := pow_le_pow_left₀ hρ.le hz 2
          rw [sq_abs] at hsq
          exact hr.trans (mul_le_mul_of_nonneg_left hsq hr')
        _ ≤ ∑ x, r * (z x)^2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg hr' (sq_nonneg _))
        _ ≤ (Fintype.card X : ℝ) * en v := by rw [← mul_sum]; exact hw v
        _ ≤ Fintype.card X := mul_le_of_le_one_right hX.le hv
    linarith only [hg,hl,hX]
  refine le_trans ?_ hbad
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hz⟩ := mem_filter.mp hx
  change 3*ρ < |z x| at hz
  refine mem_filter.mpr ⟨hx,?_⟩
  by_contra! hh
  obtain ⟨hl,hu⟩ := abs_le.mp hh
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  exact hz.not_ge (abs_le.mpr ⟨by linarith only [ha₁,hl],by linarith only [ha₂,hu]⟩)

end LogRank.Vineyard
