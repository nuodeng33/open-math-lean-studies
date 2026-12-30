module

public import LogRank.JointAddressMenuExtend

/-! A policy stores a group of h row letters. Cutting a realized query
to any base pair with its address in that group costs nothing. -/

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

open SlotMove

theorem probe_cut (x : Fin s → X) (y : Fin s → Y) :
    probe f z R S x y =
      cut (fun i : ↥R => i.val.1 = x) (fun v : ↥S => v.val.1 = y)
      (fun i v => entry (i.val.2 (z (RelayGrid.addr f x y)))
        (v.val.2 (z (RelayGrid.addr f x y)))) := by
  funext i v
  unfold probe cut
  split
  next h =>
    change entry (i.val.2 (z (RelayGrid.addr f i.val.1 v.val.1)))
      (v.val.2 (z (RelayGrid.addr f i.val.1 v.val.1))) = _
    rw [h.1,h.2]
  rfl

theorem menuCover {h : ℕ} (hs : 2^s ≤ j*h) (hd : h*d ≤ k) (ht : 1 ≤ t)
    (R : Finset (Input X s d)) (S : Finset (Input Y s d)) :
    ∃ C : Finset (Policy ↥R ↥S k), C.Nonempty ∧ C.card ≤ j ∧
      ∀ (f : X → Y → Bool) (z : (Fin s → Bool) ≃ Fin (2^s)),
        ∀ F ∈ targets f z R S, ∃ a ∈ C, F ∈ attainable t a := by
  have hh : Fintype.card (Paths.Bits d)^h ≤ 2^k := by
    rw [show Fintype.card (Paths.Bits d) = 2^d by simp [Paths.Bits,Paths.Word],
      ← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hd
  obtain ⟨C,hC,hj,h⟩ := SlotMenu.cover (m := 2^s) entry entry_sq (by positivity) hs hh ht
  let e (i : ↥R) := i.val.2
  let d' (v : ↥S) := v.val.2
  let H := fun a : Policy (Words (2^s) (Paths.Bits d)) (Words (2^s) (Paths.Bits d)) k =>
    onInputs e d' a
  refine ⟨C.image H,hC.image H,card_image_le.trans hj,?_⟩
  rintro f z _ ⟨⟨x,y⟩,rfl⟩
  let q := z (RelayGrid.addr f x y)
  obtain ⟨a,ha,hF⟩ := h q q
  refine ⟨H a,mem_image_of_mem H ha,?_⟩
  change probe f z R S x y ∈ attainable t (H a)
  rw [probe_cut]
  have hp : Lift (fun i v => entry (i.val.2 q) (v.val.2 q)) (H a).P (H a).Q t :=
    onInputs_mem e d' hF
  exact cutLift _ _ (zero_le_one.trans ht) hp

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]

theorem menuGroups {h : ℕ} (hs : 2^s ≤ j*h) (hd : h*d ≤ k) (ht : 1 ≤ t) :
    menuCost f z R S k t j = 0 := by
  obtain ⟨C,hc,hj,he⟩ := menuCover hs hd ht R S
  have hu := W_le_menuErr (attainable t) (targets_compact (f := f) (z := z))
    targets_nonempty C hc hj
  have h₀ : 1 ≤ j := (Finset.card_pos.mpr hc).trans_le hj
  refine le_antisymm (hu.trans ?_) ?_
  · apply (menuErr_le_iff _ targets_nonempty _ _ _ targets_compact).mpr
    intro F hF
    obtain ⟨a,ha,h⟩ := he f z F hF
    exact (Finset.inf'_le (f := fun a => strategyErr (attainable t) a F) ha).trans
      (contained h)
  exact (W_inf_nonneg _ targets_compact targets_nonempty).trans
    (W_inf_le_W _ targets_compact targets_nonempty (available (zero_le_one.trans ht)) h₀)

theorem menuUpper (hd : d ≤ k) (ht : 1 ≤ t) :
    menuCost f z R S k t (2^s) = 0 :=
  menuGroups (h := 1) (by simp) (by simpa using hd) ht

theorem menuAdaptive (hd : d ≤ k) (ht : 1 ≤ t) :
    W_inf (fun a : Policy ↥R ↥S k => attainable t a) (targets f z R S) = 0 := by
  apply le_antisymm _ (W_inf_nonneg _ targets_compact targets_nonempty)
  apply (W_inf_le_W _ targets_compact targets_nonempty (available (zero_le_one.trans ht))
    (Nat.one_le_pow s 2 (by decide))).trans
  exact (menuUpper hd ht).le

end LogRank.JointAddress
