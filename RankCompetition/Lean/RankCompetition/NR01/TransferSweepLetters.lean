module

public import RankCompetition.NR01.TransferSweep
public import RankCompetition.NR01.TransferSweepRuns

/-! When the image space adds only one linear direction to the
column space, nonzero objective values can be normalized to one.
The resulting two words have disjoint alphabets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers
open RankCompetition.NR01.Odd Odd.Gon

variable {n : ℕ} {V : Finset (Fin n → ℝ)} {W : Finset (Fin n)}
  {f : Fin n → ℝ} {φ : Functional n}

def positivePart (V : Finset (Fin n → ℝ)) (φ : Functional n) :=
  V.filter fun v => 0 < φ v

def middlePart (V : Finset (Fin n → ℝ)) (φ : Functional n) :=
  V.filter fun v => φ v = 0

lemma partition_count (V : Finset (Fin n → ℝ)) (φ : Functional n) :
    (positivePart V φ).card + (positivePart V (-φ)).card + (middlePart V φ).card = V.card := by
  have hd : Disjoint (positivePart V φ) (positivePart V (-φ)) := by
    apply disjoint_left.mpr
    intro v hv hu
    exact (mem_filter.mp hv).2.not_ge (neg_pos.mp (show 0 < -(φ v) from (mem_filter.mp hu).2)).le
  have he : positivePart V φ ∪ positivePart V (-φ) = V.filter fun v => φ v ≠ 0 := by
    ext v
    simp only [positivePart,mem_union,mem_filter,LinearMap.neg_apply,neg_pos]
    grind
  rw [← card_union_of_disjoint hd,he,add_comm]
  exact card_filter_add_card_filter_not (fun v => φ v = 0)

lemma letters (hs : Sweep V W) (ht : Test f φ) (hg : Good (band f φ) V)
    (hmiss : ∀ i ∈ W, ∀ v ∈ middlePart V φ, ¬vanishes v i) :
    ∃ g, Model g f W ∧ (W.image g).card ≤ (positivePart V φ).card := by
  have he (i) (hi : i ∈ W) : ∃ v ∈ positivePart V φ, vanishes v i := by
    obtain ⟨v,hv,hp,hz⟩ := hs i hi φ (ht.zero _ (column_mem _))
    exact ⟨v,mem_filter.mpr ⟨hv,hp.lt_of_ne fun h =>
      hmiss i hi v (mem_filter.mpr ⟨hv,h.symm⟩) hz⟩,hz⟩
  choose! v hv hz using he
  let e := fun z => (φ z)⁻¹ • z
  let g := fun i => e (v i)
  refine ⟨g,?_,?_⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hv i hi)
    obtain ⟨hu,_,hp⟩ := hg _ h₁
    change v i - φ (v i) • f ∈ hull n at hu
    refine ⟨fun j => mul_nonneg (inv_pos.mpr h₂).le (hp j),?_,?_⟩
    · have ht' := (hull n).smul_mem (φ (v i))⁻¹ hu
      rw [smul_sub,inv_smul_smul₀ h₂.ne'] at ht'
      exact ht'
    intro j hj
    simp [g,e,hz i hi j hj]
  have hsub : W.image g ⊆ (positivePart V φ).image e := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,hv i hi,rfl⟩
  exact (card_le_card hsub).trans card_image_le

variable [NeZero n]

lemma double_count (hn : 3 ≤ n) (hw : W.Nonempty) (hs : Sweep V W) (ht : Test f φ)
    (hg : Good (band f φ) V)
    (hmiss : ∀ i ∈ W, ∀ v ∈ middlePart V φ, ¬vanishes v i) :
    W.card + 2 ≤ 2*(positivePart V φ).card + 2*(positivePart V (-φ)).card := by
  obtain ⟨g,hg',hl⟩ := letters hs ht hg hmiss
  obtain ⟨k,hk',hr⟩ := letters hs ht.negate (by rw [band_negate];exact hg)
    (by simpa [middlePart] using hmiss)
  have hf : f ∉ hull n := fun h => one_ne_zero (ht.value.symm.trans (ht.zero _ h))
  have hi (i) (hi : i ∈ W) (j) (hj : j ∈ W) (he : g i = g j) (hu : k i = k j) : i = j := by
    have ht := hg'.pair hk' hn hf i hi
    rw [he,hu,hg'.pair hk' hn hf j hj] at ht
    have hh := congrArg (point n) ht
    rw [point_column hn,point_column hn] at hh
    have he' := congrArg Fin.rev (root_inj n hh)
    simpa using he'.symm
  have hw := Runs.bound_nonempty hw (hg'.word hn) (hk'.word hn) hi
  omega

end RankCompetition.NR01.Transfer.Fibers
