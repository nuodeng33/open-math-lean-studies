module

public import TensorFrontiers.TR10.HighDegree.Exchange

/-! Covering the complementary slots under the tangent dimension bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n} {F : Frame T r}

namespace System

variable (S : System F) {x : Config d n} {I : Finset (Fin d)} {h : Fin d}

/-- If every complementary slot has too large a cyclic space, every one
must cover an entire private quotient. There are too few such covers. -/
theorem count (hd : 3 ≤ d) (hs : Symmetric T) (hr : Room F.m) (hx : Minimal F.m x I)
    (hfat : Ceiling F.m (d-1) ∨ Fat F.m x I) (hh : h ∈ Iᶜ)
    (hbig : ∀ k ∈ Iᶜ, (S.classOf h).card < finrank ℂ (S.reach k (F.m x))) :
    False := by
  let C := S.classOf h
  let G (i : Fin d) := (Iᶜ).filter (S.good x I i)
  have hci : Cᶜ ⊆ I := by
    intro i hi
    by_contra he
    exact mem_compl.mp hi (S.outside_subset hs hx.toLarge hh (mem_compl.mpr he))
  have hdim := hr.ceiling x hx.nz
  rw [← hx.toLarge.all] at hdim
  have cov : Iᶜ ⊆ (Cᶜ).biUnion G := by
    intro k hk
    by_contra hn
    have hxk : S.reach k (F.m x) ≤ dirs F.m x I :=
      S.reach_le hx.toLarge (mem_compl.mp hk)
    have hmiss : (Cᶜ).card + finrank ℂ (S.reach k (F.m x)) ≤ finrank ℂ (dirs F.m x I) := by
      refine missing_bound hci hxk fun i hi he => hn ?_
      exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hk, he⟩⟩
    have hl : C.card < finrank ℂ (S.reach k (F.m x)) := hbig k hk
    rw [card_compl, Fintype.card_fin] at hmiss
    omega
  have hlow : (Iᶜ).card ≤ ∑ i ∈ Cᶜ, (G i).card :=
    (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have hhigh : (∑ i ∈ Cᶜ, (G i).card) ≤ ∑ i ∈ I, (gap F.m x I i - 1) := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hci)
    apply Finset.sum_le_sum
    intro i hi
    have hlt := S.few_good hd hs hr hx hfat hh (hci hi) (mem_compl.mp hi)
    exact Nat.le_sub_one_of_lt hlt
  have hsums : (∑ i ∈ I, (gap F.m x I i - 1)) + I.card = ∑ i ∈ I, gap F.m x I i := by
    rw [show I.card = ∑ _i ∈ I, (1 : ℕ) by simp, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hx.gap_pos hi)
  have hgap := gap_bound F.m x I hx.nz
  rw [card_compl, Fintype.card_fin] at hlow
  omega

include S in
theorem room_transfer (hd : 3 ≤ d) (hs : Symmetric T) (hr : Room F.m)
    (hx : Minimal F.m x I) (hh : h ∈ Iᶜ) : SymBorder T r := by
  have hg : Generic (fun y => Ceiling F.m (d-1) ∨ Fat F.m y I) := by
    rcases hr with hc | ⟨_, hg⟩
    · exact fun y U hu => ⟨y, hu.mono fun _ hz => ⟨hz, .inl hc⟩⟩
    exact (hg x I hx).mono fun _ he => .inr he
  refine S.transfer (C := S.classOf h) hs
    (available_of_large hx.toLarge (mem_compl.mp hh)) (fun _ hi => S.in_class.mp hi) ?_
  intro u
  by_contra hn
  let p := (S.classOf h).card
  have hak : ∀ k ∈ Iᶜ, S.Aligned k h :=
    fun _ hk => S.in_class.mp (S.outside_subset hs hx.toLarge hh hk)
  have hgen : Generic (fun y => ∀ k ∈ Iᶜ, p < finrank ℂ (S.reach k (F.m y))) := by
    apply generic_finite (s := (↑(Iᶜ) : Set (Fin d))) (Finset.finite_toSet _)
    intro k hk
    have hka := hak k hk
    have hfail : F.l ᵥ* (S.R k u)^p ∉ before F.l (S.R k u) p := by
      rw [S.pow_transfer hka u p]
      unfold before
      simp_rw [S.pow_transfer hka]
      exact hn
    exact (generic_power F F.l (S.R k u) p hfail).mono fun y hy =>
      lt_of_lt_of_le hy (Submodule.finrank_mono (S.reach_orbit hka.1 _ _))
  obtain ⟨y, hy⟩ := (hg.and hgen) x _ (hx.near (packet_cont F.E))
  obtain ⟨hmin, hf, hreach⟩ := hy.self_of_nhds
  exact S.count hd hs hr hmin hf hh hreach

end System

end TensorFrontiers.TR10.HighDegree
