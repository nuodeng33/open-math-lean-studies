module

public import LogRank.WillowSteps
public import LogRank.RillRunActive
public import LogRank.RillEndTerminal

/-! Use the price to start the decreasing schedule and the rank to pay for the span. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine RillRun
variable {X Y Z V I : Type} {a b d e j k l m n p q r s t u v B C G K L W : ℕ}
    {f : X → Y → Bool} {c A : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty Y]

private theorem start (h : Plan n p s B k L c) (hwid : Span n B L W)
    (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^W)
    (hp : Price (Paths.signed f) A) (hA : |A| ≤ (B:ℝ)^(RillRun.first n p)) :
    ∃ (d : ℕ) (z : X → Fin d → ℝ),
      Stage n f z (fun _ => 1) (fun _ => univ) B c 0 (RillRun.first n p) k k := by
  obtain ⟨d,l,w,hd,hl,hw,ht⟩ := hp.short
  have hb := h.toParameters.lo
  have hk := h.order
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hr)
  have hc : W+1 ≤ RillRun.charge n B 0 := by
    rw [RillRun.charge,pow_zero,mul_one]
    exact le_trans (by have := hwid.cap;omega) (Nat.le_self_pow (by decide : 3 ≠ 0) B)
  refine ⟨d,l,hk,fun _ => ⟨le_rfl,hk⟩,?_,fun _ => univ_nonempty,?_,?_⟩
  · have hW := width_start (k := RillRun.charge n B 0 - 1) l hb
      (by rw [Fintype.card_fin,hd];exact hs.trans (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [Nat.sub_add_cancel (by omega)] at hW
    exact hW
  · intro x
    rw [RillRun.radius,pow_zero,mul_one]
    apply (WeightToll.initial hb hk (fun _ => ⟨le_rfl,hk⟩) (l x)).trans
    exact (mul_le_of_le_one_right (sq_nonneg _) (hl x)).trans
      (pow_le_pow_right₀ (b_one hb) (by omega))
  intro x y _
  apply fits_start
  apply Represents.extend (k := 1) hk
  refine ⟨place (letter (Fin d)) (w y),place_out _ _ (no_letter (Fin d)),?_,?_⟩
  · rw [en_place]
    exact (hw y).trans ((sq_abs A).symm.trans_le (pow_le_pow_left₀ (abs_nonneg A) hA _))
  intro i
  rw [read_letters,sub_dotProduct,ht,ht]

theorem ready (h : Plan n p s B k L c) (hwid : Span n B L W)
    (hi : Grade.RillCap.Inverse n) (hf : (commMatrix f).rank ≤ r) (hr : r+1 ≤ B^W)
    (hp : Price (Paths.signed f) A) (hA : |A| ≤ (B:ℝ)^(RillRun.first n p)) :
    Ready n r B f := by
  have hsched := Run.schedule h.large p
  obtain ⟨d,z,hz⟩ := Willow.start h hwid hf hr hp hA
  have hb := h.toParameters.lo
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans hr)
  have hj : duration n p ≤ rounds n*p := by
    unfold duration rounds
    have := h.many
    ring_nf
    omega
  have hl := h.length hj
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ :=
    Willow.iterate hwid h hi hs hsched le_rfl hl hz
  rw [Nat.zero_add] at hen hW
  exact ⟨Ribbon.high h.toParameters,hwid.small_rank hr,Alphabet z',inferInstance,
    lastLength (duration n p) k,activeRows z',P,by omega,h.alphabet hj (hW.card hb hu),
    fun x => (active_rows_en z' x).trans ((WeightToll.forward hb _ _ _).trans
      ((hen x).trans (h.last hj))),h.marks hj hC,
    fun x y hy => active_represents (hrep x y hy).represents⟩

end LogRank.Willow
