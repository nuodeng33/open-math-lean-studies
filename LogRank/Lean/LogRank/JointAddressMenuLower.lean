module

public import LogRank.JointAddressMenuCore

/-! The address depends only on the finite menu. One target witnesses
the lower bound against all later prices, tolerances and responses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu RelayCost
open scoped Classical

variable {X Y : Type} {s d k j b n ℓ : ℕ} {t : ℝ}
    {f : X → Y → Bool} {z : (Fin s → Bool) ≃ Fin (2^s)}
    {R : Finset (Input X s d)} {S : Finset (Input Y s d)}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

omit [Nonempty X] [Nonempty Y] in
theorem menuPair (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(j*k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (C : Finset (Policy ↥R ↥S k)) (hc : C.card ≤ j) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    ∃ (x : Fin s → X) (y : Fin s → Y), ∀ a ∈ C, ∀ t ε : ℝ,
      0 ≤ t → 0 ≤ ε → ∀ F ∈ attainable t a,
      (∀ (i : ↥R) (v : ↥S), i.val.1 = x → v.val.1 = y →
        |probe f z R S x y i v - F i v| ≤ ε) →
      Real.sqrt (Fintype.card (Paths.Bits d):ℝ)*(3/4-ε) ≤ t := by
  obtain ⟨U,hU⟩ := SlotMenu.join C hc
  obtain ⟨x,y,a,c,ha,hc'⟩ := pair hf hn hs hb hk hR hS
    U.unitP U.unitQ U.boundP U.boundQ z
  refine ⟨x,y,?_⟩
  intro w hw t ε ht hε F hF herr
  have h : Lift F U.P U.Q t := hU w hw t hF
  apply fiber U.unitP U.unitQ ha hc' ht h hε
  intro i v hi hv
  rw [← probe_on hi hv]
  exact herr i v hi hv

omit [Nonempty X] [Nonempty Y] in
theorem menuSimultaneous (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(j*k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (C : Finset (Policy ↥R ↥S k)) (hc : C.card ≤ j) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    ∃ F ∈ targets f z R S, ∀ a ∈ C, ∀ t : ℝ, 0 ≤ t →
      3/4 - t/Real.sqrt (Fintype.card (Paths.Bits d):ℝ) ≤ strategyErr (attainable t) a F := by
  obtain ⟨x,y,h⟩ := menuPair hf hn hs hb hk hR hS C hc z
  let F := probe f z R S x y
  refine ⟨F,⟨(x,y),rfl⟩,?_⟩
  intro a ha t ht
  rw [strategyErr_eq_infDist_S]
  apply (Metric.le_infDist (available ht a)).mpr
  intro G hG
  have hl := h a ha t (dist F G) ht dist_nonneg G hG (fun i v _ _ => coordinate i v)
  rw [sub_le_comm,le_div_iff₀ (by positivity),mul_comm]
  exact hl

/-- The finite closed-cover theorem is applied before passing to the
infimum over the full family of real policies. -/
theorem menuSelected {Z : Type*} [Finite Z] [Nonempty Z] (L : Z → Policy ↥R ↥S k)
    (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(j*k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (hj : 1 ≤ j) (ht : 0 ≤ t) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    3/4 - t/Real.sqrt (Fintype.card (Paths.Bits d):ℝ) ≤
      W (fun a => attainable t (L a)) (targets f z R S) j := by
  by_contra! h
  obtain ⟨D,_,hd,hcover⟩ :=
    (W_le_iff_closed_nbhd_cover (fun a => attainable t (L a)) targets_compact
      targets_nonempty hj (W (fun a => attainable t (L a)) (targets f z R S) j)).mp le_rfl
  obtain ⟨F,hF,he'⟩ := menuSimultaneous hf hn hs hb hk hR hS (D.image L)
    (card_image_le.trans hd) z
  obtain ⟨a,ha,hd'⟩ := Set.mem_iUnion₂.mp (hcover hF)
  exact h.not_ge ((he' (L a) (mem_image_of_mem L ha) t ht).trans hd')

private theorem menuSubfamily (C : Finset (Policy ↥R ↥S k)) (hc : C.Nonempty)
    (hd : C.card ≤ j) (t : ℝ) :
    W (fun a : ↥C => attainable t a.val) (targets f z R S) j ≤
      menuErr (attainable t) (targets f z R S) C hc := by
  let H := fun a : ↥C => attainable t a.val
  have : Nonempty ↥C := hc.to_subtype
  have hh : (univ : Finset ↥C).card ≤ j := by simpa using hd
  apply (W_le_menuErr H targets_compact targets_nonempty _ univ_nonempty hh).trans
  apply (menuErr_le_iff _ targets_nonempty _ _ _ targets_compact).mpr
  intro F hF
  apply le_trans _ (menuPointErr_le_menuErr (attainable t) targets_compact C hc hF)
  apply Finset.le_inf'
  intro a ha
  exact Finset.inf'_le (f := fun a => strategyErr H a F) (mem_univ (⟨a,ha⟩ : ↥C))

theorem menuLower (hf : Avoids f ℓ)
    (hn : 1 ≤ n) (hs : 66*n ≤ s) (hb : b+1 ≤ n*ℓ)
    (hk : 2^18*(j*k+(b+1)+height (2^s*d+1)+1) ≤ 2^(8*n))
    (hR : Fintype.card (Input X s d) ≤ 2^b*R.card)
    (hS : Fintype.card (Input Y s d) ≤ 2^b*S.card)
    (hj : 1 ≤ j) (ht : 0 ≤ t) (z : (Fin s → Bool) ≃ Fin (2^s)) :
    3/4 - t/Real.sqrt (Fintype.card (Paths.Bits d):ℝ) ≤ menuCost f z R S k t j := by
  apply le_csInf (W_set_nonempty (fun a : Policy ↥R ↥S k => attainable t a)
    (targets f z R S) hj)
  rintro _ ⟨C,hc,hd,rfl⟩
  have : Nonempty ↥C := hc.to_subtype
  exact (menuSelected (fun a : ↥C => a.val) hf hn hs hb hk hR hS hj ht z).trans
    (menuSubfamily C hc hd t)

end LogRank.JointAddress
