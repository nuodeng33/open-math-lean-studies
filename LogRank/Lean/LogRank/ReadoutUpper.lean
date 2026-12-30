module

public import LogRank.ReadoutIntrinsic
public import LogRank.ReadoutResidual

/-! A menu of at most two to the k real devices obtained by reading an actual prefix of the column basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem build (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hd : (r:ℝ)+1 ≤ a*d) (hw : 2 * (3*a)^d ≤ b) :
    ∃ D : Device Y a b, ∀ i, (bitMatrix f).row i ∈ profiles D := by
  cases isEmpty_or_nonempty X with
  | inl hi =>
    obtain ⟨D⟩ := pool Y ha hb
    exact ⟨D,isEmptyElim⟩
  | inr hi =>
    obtain ⟨n,m,z,u,T,hn,hm,h⟩ := Shell.compress f hr ha hd
    have hp : 1 ≤ m := by
      by_contra! h0
      have he : m = 0 := by omega
      subst m
      obtain ⟨i⟩ := hi
      have hu := h.output i
      simp [dotProduct] at hu
    let D : Device Y a b := ⟨n,m,hp,by linarith,T,h.cost⟩
    exact ⟨D,profile_mem D f z u h⟩

variable [Nonempty X]

omit [Nonempty Y] in
theorem exact_menu (f : X → Y → Bool) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (D : Fin k → Device Y a b) (v : X → Fin k) (hj : k ≤ j)
    (he : ∀ i, (bitMatrix f).row i ∈ profiles (D (v i))) :
    cost f a b j = 0 := by
  have hn : (univ : Finset (Fin k)).Nonempty := ⟨v (Classical.choice ‹Nonempty X›),mem_univ _⟩
  have hp : 1 ≤ j := (Finset.card_pos.mpr hn).trans_le
    (show (univ : Finset (Fin k)).card ≤ j by simpa using hj)
  apply le_antisymm _ (nonnegative f ha hb hp)
  apply (W_le_menuErr profiles (Mail.rows_compact f) (Mail.rows_nonempty f)
    (univ.image D) (hn.image D) (card_image_le.trans (by simpa using hj : (univ : Finset (Fin k)).card ≤ j))).trans
  apply (menuErr_le_iff _ (Mail.rows_nonempty f) _ _ _ (Mail.rows_compact f)).mpr
  rintro _ ⟨i,rfl⟩
  apply (Finset.inf'_le (f := fun w => strategyErr profiles w ((bitMatrix f).row i))
    (mem_image_of_mem _ (mem_univ (v i)))).trans
  rw [strategyErr_eq_infDist_S, Metric.infDist_zero_of_mem (he i)]

theorem upper (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hk : k ≤ r) (hd : ((r-k:ℕ):ℝ)+2 ≤ a*d) (hw : 2 * (3*a)^d ≤ b) :
    cost f a b (2^k) = 0 := by
  obtain ⟨code,hc⟩ := residual f hr hk
  choose D hD using fun t => build _ (hc t) ha hb
    (show ((r-k+1:ℕ):ℝ)+1 ≤ a*d by push_cast; linarith only [hd]) hw
  let e := Fintype.equivFinOfCardEq
    (show Fintype.card (Fin k → Bool) = 2^k by simp)
  apply exact_menu f ha hb (D ∘ e.symm) (e ∘ code) le_rfl
  intro i
  rw [Function.comp_apply,Function.comp_apply,e.symm_apply_apply]
  exact hD (code i) ⟨i,rfl⟩

theorem upper_one (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hd : (r:ℝ)+1 ≤ a*d) (hw : 2 * (3*a)^d ≤ b) :
    cost f a b 1 = 0 := by
  obtain ⟨D,hD⟩ := build f hr ha hb hd hw
  exact exact_menu f ha hb (fun _ => D) (fun _ => 0) le_rfl hD

end LogRank.Readout
