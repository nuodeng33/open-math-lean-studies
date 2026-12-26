module

public import RankCompetition.NR01.TransferLinearSplit

/-! The same conclusion applies if only the direction space of
one of the two affine slices splits by coordinate blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {S : Finset (Finset (Fin r))} {B : Finset (Fin r)}

def Keeps (p : Pair n r) (B : Finset (Fin r)) :=
  ∀ z ∈ p.flip.dir, (B : Set (Fin r)).indicator z ∈ p.flip.dir

lemma Keeps.harmonic (h : Keeps p B) (hn : 3 ≤ n) :
    HarmonicRows (part (fun i => p.U i.rev) (fun k j => p.H j k) B) := by
  intro i j
  let z := (B : Set (Fin r)).indicator (p.U i.rev - p.U j.rev)
  have hz : z ∈ p.flip.dir := by
    apply h
    rw [Pair.dir_iff,map_sub]
    exact ⟨p.flip.space.sub_mem (p.flip.H_mem _) (p.flip.H_mem _),
      sub_eq_zero.mpr ((p.flip.mass_H hn i.rev).trans (p.flip.mass_H hn j.rev).symm)⟩
  let x := (p.flip.project z).re
  let y := (p.flip.project z).im
  refine ⟨-cos (theta n)*x + sin (theta n)*y,sin (theta n)*x + cos (theta n)*y,?_⟩
  intro k
  have hh := coordinates hn (p.flip.image_mem hz.1) k
  change p.flip.image z k = cos (theta n)*p.flip.mass z - cos (axis k)*x + sin (axis k)*y at hh
  rw [hz.2,axis,cos_add,sin_add] at hh
  calc
    _ = p.flip.image z k := by
      rw [Pair.image_apply,part,part,← sum_sub_distrib]
      have he : ∑ l ∈ B, p.flip.U k l * z l = ∑ l, p.flip.U k l * z l := by
        apply sum_subset (subset_univ _)
        intro l _ hl
        simp [z,hl]
      rw [← he]
      apply sum_congr rfl
      intro l hl
      simp only [z,Set.indicator_of_mem (show l ∈ (B : Set (Fin r)) from hl),Pi.sub_apply]
      change p.U i.rev l * p.H k l - p.U j.rev l * p.H k l =
        p.H k l * (p.U i.rev l - p.U j.rev l)
      ring
    _ = _ := by rw [hh];ring

theorem Keeps.lower (h : Keeps p B) (hn : 3 ≤ n)
    (hb : 7*B.card ≤ 5*r) (hc : 7*Bᶜ.card ≤ 5*r) : prediction n ≤ r := by
  refine lower_split hn (fun i => p.u_nn i.rev) (fun k j => p.h_nn j k) ?_ hb hc (h.harmonic hn)
  intro i j
  exact ((show slack n i j = G i.rev j by simpa using rev_entry i.rev j).trans
    (p.prod i.rev j).symm)

structure DirectionBlocks (p : Pair n r) (S : Finset (Finset (Fin r))) : Prop where
  partition : Partition S
  keeps : ∀ T ∈ S, Keeps p T

lemma DirectionBlocks.group (h : DirectionBlocks p S)
    (hg : ∀ T ∈ S, T ⊆ B ∨ T ⊆ Bᶜ) : Keeps p B := by
  intro z hz
  let U := S.filter (fun T => T ⊆ B)
  let f := fun T : Finset (Fin r) => (T : Set (Fin r)).indicator z
  have he : (B : Set (Fin r)).indicator z = ∑ T ∈ U, f T := by
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ B
    · have hh : i ∈ S.biUnion id := by rw [h.partition.1];simp
      obtain ⟨T,ht,ht'⟩ := mem_biUnion.mp hh
      have hu : T ∈ U := mem_filter.mpr ⟨ht,(hg T ht).resolve_right
        (fun hs => (mem_compl.mp (hs ht')) hi)⟩
      rw [sum_eq_single_of_mem T hu]
      · simp [hi,f,show i ∈ T from ht']
      intro D hd hne
      have hn : i ∉ D := fun he =>
        disjoint_left.mp (h.partition.2 (mem_filter.mp hd).1 ht hne) he ht'
      simp [f,hn]
    rw [Set.indicator_of_notMem hi]
    symm
    exact sum_eq_zero (fun T ht => Set.indicator_of_notMem
      (fun hk => hi ((mem_filter.mp ht).2 hk)) z)
  rw [he]
  exact p.flip.dir.sum_mem (fun T ht => h.keeps T (mem_filter.mp ht).1 z hz)

theorem DirectionBlocks.lower (h : DirectionBlocks p S) (hn : 3 ≤ n)
    (hs : ∀ B ∈ S, 7*B.card ≤ 5*r) : prediction n ≤ r := by
  have hr := pair_budget p hn
  have hk : SmallGroups S := ⟨h.partition,hs⟩
  obtain ⟨B,hb,hc,ht⟩ := hk.split (by omega)
  exact (h.group ht).lower hn hb hc

theorem big_direction_block (p : Pair n r) (hn : 3 ≤ n) (hr : r < prediction n)
    (hs : DirectionBlocks p S ∨ DirectionBlocks p.flip S) :
    ∃ B ∈ S, 5*r < 7*B.card := by
  by_contra! he
  exact hr.not_ge (hs.elim (fun h => h.lower hn he) (fun h => h.lower hn he))

end RankCompetition.NR01.Transfer
