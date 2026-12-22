module

public import SignBudget.Packets

@[expose] public section

set_option autoImplicit false
open scoped Polynomial Matrix
noncomputable section
namespace SignBudget.Pencil

namespace RationalTest
open Finset

def firstLayer (S : Finset Packet) : Finset Packet :=
  S.filter fun v => ∀ w ∈ S, raw v ^ power w ≤ raw w ^ power v

/-- A tie between equal positive radicals is settled by the least exponent.
No radical or quantification over a continuous domain enters this rule. -/
def choosePacket (S : Finset Packet) : Packet :=
  if h : (firstLayer S).Nonempty then (firstLayer S).min' h else toLex (1,0)

variable {r : ℕ} {F : Form r}

def winner (F : Form r) : Packet :=
  choosePacket (good F (Fintype.card (Box F)) (crest (pencil F)))

private theorem choosePacket_spec (S : Finset Packet)
    (hv : ∀ w ∈ S, Valid w) {u : ℝ} (hmin : IsLeast (↑(S.image height) : Set ℝ) u) :
    Valid (choosePacket S) ∧ height (choosePacket S) = u := by
  obtain ⟨v,hv',he⟩ := Finset.mem_image.mp hmin.1
  have hu (w) (hw : w ∈ S) : u ≤ height w := hmin.2 (Finset.mem_image_of_mem height hw)
  have h : v ∈ firstLayer S := by
    refine Finset.mem_filter.mpr ⟨hv',fun w hw => ?_⟩
    exact (prior_iff (hv v hv') (hv w hw)).mpr (he ▸ hu w hw)
  have hw : choosePacket S ∈ firstLayer S := by
    have hn : (firstLayer S).Nonempty := ⟨v,h⟩
    rw [choosePacket,dite_eq_left hn]
    exact min'_mem _ _
  obtain ⟨hk,hb⟩ := mem_filter.mp hw
  refine ⟨hv _ hk,le_antisymm ?_ (hu _ hk)⟩
  exact ((prior_iff (hv _ hk) (hv v hv')).mp (hb v hv')).trans_eq he

theorem winner_spec (hr : 0 < r) (hF : ∀ z, 0 ≤ MvPolynomial.eval z F)
    (hu : 0 < infVal F) : Valid (winner F) ∧ height (winner F) = locate F := by
  let L := Fintype.card (Box F)
  have hL : 0 < L := by
    unfold L
    rw [card_grid]
    exact pow_pos (box_pos F) _
  let S := good F L (crest (pencil F))
  have hv (w : Packet) (hw : w ∈ S) : Valid w :=
    valid_full hL (mem_filter.mp hw).1
  apply choosePacket_spec S hv
  have he := good_image (f := crest (pencil F)) hr hF hL
  rw [he]
  let U := acceptedStrict L (fun _ => crest (pencil F)) (accept (pencil F) (startVec F))
  have hn : U.Nonempty := by
    by_contra h
    have hpos := hu.trans_le (locate_bounds hr hF hu).1
    rw [locate,selectedStrict,dite_eq_right h] at hpos
    exact lt_irrefl _ hpos
  rw [locate,selectedStrict,dite_eq_left hn]
  exact ⟨min'_mem _ _, fun _ hw => min'_le _ _ hw⟩

def root (F : Form r) (p : ℕ) : ℝ :=
  raw (winner F) ^ ((↑(power (winner F) * (2*p)) : ℝ)⁻¹)

theorem root_eq (p : ℕ) (hr : 0 < r) (hF : ∀ z, 0 ≤ MvPolynomial.eval z F)
    (hu : 0 < infVal F) :
    root F p = (locate F) ^ ((↑(2*p : ℕ) : ℝ)⁻¹) := by
  obtain ⟨hv,he⟩ := winner_spec hr hF hu
  rw [root, ← he, height, Nat.cast_mul, mul_inv,Real.rpow_mul hv.2.le]

end RationalTest
end SignBudget.Pencil

namespace SignBudget.MF01

open Pencil Set Filter Topology

/-- Final formula. Integer powers and coefficient comparisons suffice
before the last root in RationalTest.root. -/
def oneRoot (m : ℕ) (δ : ℝ) : ℝ :=
  RationalTest.root (MvPolynomial.map (Center.atGap δ) (rationalScore m (2^m))) (2^m)

theorem oneRoot_eq (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    oneRoot m δ = A m δ := by
  have hhi : 0 < E m δ := positive_error m hd h1
  have h : 0 < infVal (score m (2^m) δ) :=
    lt_of_lt_of_le (by positivity) (score_lower m _ hd h1 (by positivity))
  have hr : 0 < width m := by unfold width; positivity
  unfold oneRoot A
  rw [rationalScore_eq]
  exact RationalTest.root_eq _ hr (score_nonneg _ _ _) h

theorem oneRoot_bounds (m : ℕ) {δ : ℝ} (hd : 0 < δ) (h1 : δ < 1) :
    0 < oneRoot m δ ∧ oneRoot m δ / (2:ℝ)^((2*(m:ℝ)+5)/2^(m+1)) ≤ optimal m δ ∧
      optimal m δ ≤ oneRoot m δ := by
  rw [oneRoot_eq m hd h1]
  exact bounds m hd h1

theorem oneRoot_asymptotic :
    TendstoUniformlyOn (fun m δ => oneRoot m δ / optimal m δ)
      (fun _ => (1:ℝ)) atTop (Ioo 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp asymptotic ε he] with m hm
  intro δ hδ
  rw [oneRoot_eq m hδ.1 hδ.2]
  exact hm δ hδ

end SignBudget.MF01
