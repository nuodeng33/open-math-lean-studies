module

public import RankCompetition.NR01.TransferSweepLetters

/-! Count all signs in the common normalized slice, including
columns for which the shift coefficient vanishes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ} [NeZero n] {V : Finset (Fin n → ℝ)} {W : Finset (Fin n)}
  {f : Fin n → ℝ} {φ : Functional n}

lemma middle_count (hn : 3 ≤ n) (hg : Good (band f φ) V)
    (hh : ∀ i ∈ W, ∃ v ∈ middlePart V φ, vanishes v i) :
    W.card ≤ (middlePart V φ).card := by
  choose! g hv hz using hh
  have he (i) (hi : i ∈ W) : (mass n (g i))⁻¹ • g i = column i.rev := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hv i hi)
    obtain ⟨hu,hn',hp⟩ := hg _ h₁
    change g i - φ (g i) • f ∈ hull n at hu
    rw [h₂,zero_smul,sub_zero] at hu
    exact wave_projection hn hu hp hn' (hz i hi)
  have hi : Set.InjOn g W := by
    intro i hi j hj h
    have ht := he i hi
    rw [h,he j hj] at ht
    have hh := congrArg (point n) ht
    rw [point_column hn,point_column hn] at hh
    have he' := congrArg Fin.rev (root_inj n hh)
    simpa using he'.symm
  rw [← card_image_of_injOn hi]
  apply card_le_card
  intro v hv'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv'
  exact hv i hi

theorem sweep_bound (hn : 3 ≤ n) (hw : 2 ≤ W.card) (hs : Sweep V W) (ht : Test f φ)
    (hg : Good (band f φ) V) : W.card + 2 ≤ 2*V.card := by
  let D := W.filter fun i => ∃ v ∈ middlePart V φ, vanishes v i
  have hd := middle_count (W := D) hn hg (fun _ hi => (mem_filter.mp hi).2)
  have hsub : D ⊆ W := filter_subset _ _
  have hs' : Sweep V (W \ D) := fun i hi => hs i (mem_sdiff.mp hi).1
  have hp := partition_count V φ
  have hc := card_sdiff_add_card_eq_card hsub
  rcases eq_empty_or_nonempty (W \ D) with he|he
  · rw [he,card_empty] at hc
    omega
  have hb := double_count hn he hs' ht hg fun i hi v hv h =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,v,hv,h⟩)
  omega

variable {I J : Type*} [Fintype I] [Fintype J] {A : Map n I} {B : Map n J}

theorem shifted_two (ha : Positive A) (hb : Positive B) (hn : 3 ≤ n)
    (hf : f ∉ hull n) (hs : Shifted A B f W) (hcard : 2 ≤ W.card)
    {a b : ℕ} (h₁ : SpaceBound I a) (h₂ : SpaceBound J b) :
    W.card + 2 ≤ 2 * (a + b) := by
  obtain ⟨φ,ht⟩ := test_exists hf
  obtain ⟨V,hv,hA,h₁⟩ := chart_exists ha (band f φ) h₁
  obtain ⟨U,hu,hB,h₂⟩ := chart_exists hb (band f φ) h₂
  have hg : Good (band f φ) (V ∪ U) := by
    intro v h
    exact (mem_union.mp h).elim (hv v) (hu v)
  have hw : Sweep (V ∪ U) W := by
    apply sweep_pair hn ha hb hA hB
    intro i hi
    obtain ⟨x,y,t,hx,hy,he,hf⟩ := hs i hi
    have hz : column i.rev ∈ band f φ := ht.band_mem (t := 0) (by simp [column_mem])
    have h₁ := ht.band_mem hf
    have h₂ := (band f φ).sub_mem hz h₁
    rw [← he,add_sub_cancel_left] at h₂
    exact ⟨x,y,hx,hy,he,h₁,h₂⟩
  have he := (sweep_bound hn hcard hw ht hg).trans (Nat.mul_le_mul_left 2 (card_union_le _ _))
  omega

end RankCompetition.NR01.Transfer.Fibers
