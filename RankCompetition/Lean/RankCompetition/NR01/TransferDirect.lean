module

public import RankCompetition.NR01.TransferCovers
public import RankCompetition.NR01.TransferBlocks

/-! Splitting a factor row into nonnegative pieces inside the
row span gives a restricted representation by one of the pieces.
In particular this applies when the row span is a direct sum over
a partition of the coordinate labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer

open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} [NeZero n] {p : Pair n r}
  {S : Finset (Finset (Fin r))}

def Pieces (p : Pair n r) (S : Finset (Finset (Fin r))) :=
  ∀ i, ∃ f : Finset (Fin r) → Fin r → ℝ,
    (∑ B ∈ S, f B) = p.U i ∧
    ∀ B ∈ S, f B ∈ p.flip.space ∧ (∀ k, 0 ≤ f B k) ∧ ∀ k ∉ B, f B k = 0

lemma Pieces.choice (h : Pieces p S) (hn : 3 ≤ n) (i : Fin n) :
    ∃ B ∈ S, Represents p i B := by
  obtain ⟨f,hf,hb⟩ := h i
  have hh : ∑ B ∈ S, p.flip.mass (f B) = 1 := by
    rw [← map_sum,hf]
    exact p.flip.mass_H hn i
  have hex : ∃ B ∈ S, 0 < p.flip.mass (f B) := by
    by_contra! h₀
    have ht := sum_nonpos h₀
    rw [hh] at ht
    exact one_pos.not_ge ht
  obtain ⟨B,hB,hpos⟩ := hex
  obtain ⟨hmem,hp,h₀⟩ := hb B hB
  let z := (p.flip.mass (f B))⁻¹ • f B
  have hz : z ∈ p.flip.space := p.flip.space.smul_mem _ hmem
  have hm : mass n (p.flip.image z) = 1 := by
    change p.flip.mass z = 1
    unfold z
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hpos.ne']
  have he (j) (hj : column i j = 0) : p.flip.image z j = 0 := by
    have hh : ∑ D ∈ S, p.flip.image (f D) j = 0 := by
      rw [← Finset.sum_apply,← map_sum,hf]
      exact (congrFun (p.flip.image_H i) j).trans hj
    have ht := (sum_eq_zero_iff_of_nonneg (fun D hD =>
      p.flip.image_nn (hb D hD).2.1 j)).mp hh B hB
    unfold z
    rw [map_smul,Pi.smul_apply,smul_eq_mul,ht,mul_zero]
  have hxy := exposed hn i (p.flip.image_mem hz) hm he
  refine ⟨B,hB,z,fun k => mul_nonneg (inv_pos.mpr hpos).le (hp k),
    fun k hk => by simp [z,h₀ k hk],?_⟩
  ext j
  rw [coordinates hn (p.flip.image_mem hz),coordinates hn (column_mem i),hm,hxy,
    mass_column hn,point_column hn]

theorem Pieces.count (h : Pieces p S) (hn : 3 ≤ n) :
    (n:ℝ) ≤ ∑ B ∈ S, goldenRatio ^ B.card :=
  representations_bound p hn (h.choice hn)

omit [NeZero n] in
def Direct (p : Pair n r) (S : Finset (Finset (Fin r))) :=
  Partition S ∧ ∀ B ∈ S, ∀ z ∈ p.flip.space, (B : Set (Fin r)).indicator z ∈ p.flip.space

omit [NeZero n] in
lemma Direct.pieces (h : Direct p S) : Pieces p S := by
  intro i
  let f := fun B : Finset (Fin r) => (B : Set (Fin r)).indicator (p.U i)
  refine ⟨f,?_,?_⟩
  · ext k
    rw [Finset.sum_apply]
    have hu : k ∈ S.biUnion id := by rw [h.1.1];simp
    obtain ⟨B,hb,hk⟩ := mem_biUnion.mp hu
    rw [sum_eq_single_of_mem B hb]
    · exact Set.indicator_of_mem (show k ∈ (B : Set (Fin r)) from hk) _
    intro D hd hne
    apply Set.indicator_of_notMem
    exact fun he => disjoint_left.mp (h.1.2 hd hb hne) he hk
  intro B hb
  refine ⟨h.2 B hb _ (p.flip.H_mem i),?_,fun k hk => Set.indicator_of_notMem hk _⟩
  intro k
  by_cases hk : k ∈ B
  · rw [show f B k = p.U i k from Set.indicator_of_mem hk _]
    exact p.u_nn _ _
  exact le_of_eq (Set.indicator_of_notMem hk _).symm

theorem Direct.count (h : Direct p S) (hn : 3 ≤ n) :
    (n:ℝ) ≤ ∑ B ∈ S, goldenRatio ^ B.card :=
  h.pieces.count hn

end RankCompetition.NR01.Transfer
