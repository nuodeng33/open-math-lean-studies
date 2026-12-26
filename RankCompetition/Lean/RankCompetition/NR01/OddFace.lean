module

public import RankCompetition.NR01.OddGraph
public import RankCompetition.NR01.OddTransverse

/-!
# From a nearly maximal slice to sparse normalization

Only the original coordinate zero sets and the linear projection are used.
In particular, the simplex and all transverse neighbors are constructed
rather than provided as an extra hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ} {n : ℕ}

structure Picture (n : ℕ) (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) where
  space : Submodule ℝ (I → ℝ)
  mass : (I → ℝ) →ₗ[ℝ] ℝ
  proj : (I → ℝ) →ₗ[ℝ] ℂ
  dir : ∀ z, z ∈ W ↔ z ∈ space ∧ mass z = 0
  mem : ∀ x : Points W b, x.val ∈ space
  norm : ∀ x : Points W b, mass x.val = 1
  marks : Finset (Points W b)
  count : marks.card = n
  root : ∀ x ∈ marks, proj x.val ^ n = 1
  inj : ∀ x ∈ marks, ∀ y ∈ marks, proj x.val = proj y.val → x = y

namespace Packet

variable (P : Packet W b)

def T : Finset I := P.U \ P.L

theorem v_pos {i : I} (hi : i ∈ P.L) : 0 < (P.v i).val i := by
  refine ((P.v i).property.1.2 i).lt_of_ne ?_
  intro h
  have he := mem_active.mpr h.symm
  rw [P.act i hi] at he
  exact notMem_erase _ _ he

theorem v_zero {i j : I} (hi : i ∈ P.L) (hj : j ∈ P.U) (hne : j ≠ i) :
    (P.v i).val j = 0 := by
  apply mem_active.mp
  rw [P.act i hi]
  exact mem_erase.mpr ⟨hne, hj⟩

theorem v_T {i k : I} (hi : i ∈ P.L) (hk : k ∈ P.T) : (P.v i).val k = 0 := by
  obtain ⟨hku, hkl⟩ := mem_sdiff.mp hk
  exact P.v_zero hi hku fun e => hkl (e.symm ▸ hi)

theorem determined (M : Picture n W b) {z : I → ℝ}
    (hz : z ∈ M.space) (hu : ∀ i ∈ P.U, z i = 0) : z = 0 := by
  obtain ⟨i, hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) P.three)
  have e : z = M.mass z • (P.v i).val := by
    apply sub_eq_zero.mp
    refine (P.v i).property.2 _ ((M.dir _).mpr ⟨M.space.sub_mem hz
      (M.space.smul_mem _ (M.mem _)), ?_⟩) ?_
    · simp [M.norm]
    · intro j hj
      have hju : j ∈ P.U := by
        rw [P.act i hi] at hj
        exact (mem_erase.mp hj).2
      simp [hu j hju, mem_active.mp hj]
  have he : M.mass z * (P.v i).val i = 0 :=
    (congrFun e i).symm.trans (hu i (P.subset hi))
  have hm := (mul_eq_zero.mp he).resolve_right (P.v_pos hi).ne'
  simpa [hm] using e

theorem reconstruct (M : Picture n W b) {z : I → ℝ}
    (hz : z ∈ M.space) (ht : ∀ k ∈ P.T, z k = 0) :
    z = ∑ i ∈ P.L, (z i / (P.v i).val i) • (P.v i).val := by
  apply sub_eq_zero.mp
  refine P.determined M (M.space.sub_mem hz
    (M.space.sum_mem fun _ _ => M.space.smul_mem _ (M.mem _))) ?_
  intro j hj
  rw [Pi.sub_apply, Finset.sum_apply]
  by_cases h : j ∈ P.L
  · rw [sum_eq_single_of_mem j h]
    · simp [(P.v_pos h).ne']
    · intro i hi ne
      simp [P.v_zero hi hj ne.symm]
  · rw [ht j (mem_sdiff.mpr ⟨hj,h⟩)]
    have he : ∀ i ∈ P.L, ((z i / (P.v i).val i) • (P.v i).val) j = 0 :=
      fun i hi => by simp [P.v_zero hi hj (fun eq => h (eq.symm ▸ hi))]
    rw [sum_eq_zero he, sub_zero]

theorem many_transverse (M : Picture n W b) (hs : Rich W b)
    : 3 ≤ P.T.card := by
  by_contra! h
  obtain ⟨j,hj,z,hz⟩ := hs.escape P.U P.T P.big sdiff_subset (by omega)
  have hzj := mem_active.mp (hz (mem_insert_self _ _))
  have hzt : ∀ k ∈ P.T, z.val k = 0 := fun _ hk => mem_active.mp (hz (mem_insert_of_mem hk))
  have hex : ∃ i ∈ P.L, 0 < z.val i := by
    by_contra! hall
    have hzero : z.val = 0 := by
      apply P.determined M (M.mem z)
      intro i hi
      by_cases hil : i ∈ P.L
      · exact le_antisymm (hall i hil) (z.property.1.2 i)
      · exact hzt i (mem_sdiff.mpr ⟨hi,hil⟩)
    have hm := M.norm z
    rw [hzero, map_zero] at hm
    exact zero_ne_one hm
  have pos (i : I) (hi : i ∈ P.L) : 0 < (P.v i).val j := by
    refine ((P.v i).property.1.2 j).lt_of_ne ?_
    intro e
    have h' := mem_active.mpr e.symm
    rw [P.act i hi] at h'
    exact hj (mem_erase.mp h').2
  have e := congrFun (P.reconstruct M (M.mem z) hzt) j
  rw [Finset.sum_apply, hzj] at e
  apply e.not_lt
  apply sum_pos'
  · intro i hi
    exact mul_nonneg (div_nonneg (z.property.1.2 i) (P.v_pos hi).le) (pos i hi).le
  · obtain ⟨i, hi, hp⟩ := hex
    exact ⟨i, hi, mul_pos (div_pos hp (P.v_pos hi)) (pos i hi)⟩

theorem small (M : Picture n W b) (hs : Rich W b)
    : P.L.card ≤ finrank ℝ W - 2 := by
  have h := P.many_transverse M hs
  unfold T at h
  rw [card_sdiff_of_subset P.subset, P.big] at h
  omega

theorem frame_exists (M : Picture n W b) (hs : Rich W b)
    (hW : NoRay W) (localMarks : ∀ i ∈ P.L, P.v i ∈ M.marks ∧
      ∀ y, Linked (P.v i) y → y ∈ M.marks) :
    ∃ F : Frame n I, F.space = M.space ∧ F.mass = M.mass ∧ F.L = P.L := by
  have hs' (i : I) : Nonempty (Star (P.v i)) := hs.stars hW _
  let s (i : I) := Classical.choice (hs' i)
  let w (i k : I) := (s i).next k
  have hkA {i k : I} (hi : i ∈ P.L) (hk : k ∈ P.T) :
      k ∈ active (P.v i).val := mem_active.mpr (P.v_T hi hk)
  have vmark {i : I} (hi : i ∈ P.L) : P.v i ∈ M.marks := (localMarks i hi).1
  have wmark {i k : I} (hi : i ∈ P.L) (hk : k ∈ P.T) : w i k ∈ M.marks :=
    (localMarks i hi).2 _ ⟨k,hkA hi hk,(s i).omits _ (hkA hi hk),(s i).kept _ (hkA hi hk)⟩
  have keep {i k j : I} (hi : i ∈ P.L) (hk : k ∈ P.T)
      (hj : j ∈ P.U) (hji : j ≠ i) (hjk : j ≠ k) : (w i k).val j = 0 :=
    mem_active.mp ((s i).kept k (hkA hi hk) j (mem_active.mpr (P.v_zero hi hj hji)) hjk)
  have keepL {i k j : I} (hi : i ∈ P.L) (hk : k ∈ P.T) (hj : j ∈ P.L)
      (hji : j ≠ i) : (w i k).val j = 0 :=
    keep hi hk (P.subset hj) hji fun e => (mem_sdiff.mp hk).2 (e ▸ hj)
  have wpos {i k : I} (hi : i ∈ P.L) (hk : k ∈ P.T) : 0 < (w i k).val k :=
    ((w i k).property.1.2 k).lt_of_ne fun e =>
      (s i).omits k (hkA hi hk) (mem_active.mpr e.symm)
  have wdiag {i k : I} (hi : i ∈ P.L) (hk : k ∈ P.T) : (w i k).val i ≠ 0 := by
    intro hz
    apply P.full k hk (w i k)
    intro j hj
    obtain ⟨hjk, hju⟩ := mem_erase.mp hj
    apply mem_active.mpr
    by_cases e : j = i
    · exact e.symm ▸ hz
    · exact keep hi hk hju e hjk
  have sep {i j k : I} (hi : i ∈ P.L) (hj : j ∈ P.L) (hk : k ∈ P.T) :
      M.proj (P.v i).val ≠ M.proj (w j k).val := by
    intro he
    have e : P.v i = w j k := M.inj _ (vmark hi) _ (wmark hj hk) he
    have hp := P.v_T hi hk
    rw [e] at hp
    exact (wpos hj hk).ne' hp
  have hthree : ∃ i ∈ P.L, ∃ j ∈ P.L, ∃ l ∈ P.L, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
    obtain ⟨S,_,hS,hcard⟩ := exists_subsuperset_card_eq (empty_subset P.L)
      (by simp : (∅ : Finset I).card ≤ 3) P.three
    obtain ⟨i,j,l,hij,hil,hjl,rfl⟩ := card_eq_three.mp hcard
    have hx := show ({i,j,l} : Finset I) ⊆ P.L from hS
    exact ⟨i, hx (by simp), j, hx (by simp), l, hx (by simp), hij, hil, hjl⟩
  refine ⟨{
    space := M.space
    mass := M.mass
    proj := M.proj
    L := P.L
    T := P.T
    v := fun i => (P.v i).val
    w := fun i k => (w i k).val
    triple := hthree
    hasEdge := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) (P.many_transverse M hs))
    v_mem := fun _ _ => M.mem _
    w_mem := fun _ _ _ _ => M.mem _
    mv := fun _ _ => M.norm _
    mw := fun _ _ _ _ => M.norm _
    v_pos := fun _ hi => P.v_pos hi
    w_pos := fun _ hi _ hk => wpos hi hk
    v_L := fun _ hi _ hj ne => P.v_zero hi (P.subset hj) ne
    v_T := fun _ hi _ hk => P.v_T hi hk
    w_L := fun _ hi _ hk _ hj hji => keepL hi hk hj hji
    w_T := ?_
    determine := ?_
    v_root := fun _ hi => M.root _ (vmark hi)
    w_root := fun _ hi _ hk => M.root _ (wmark hi hk)
    chord_ne := fun _ hi _ hk => sep hi hi hk
    separated := ?_
  }, rfl, rfl, rfl⟩
  · intro i hi k hk l hl ne
    obtain ⟨hlu, hll⟩ := mem_sdiff.mp hl
    exact keep hi hk hlu (fun e => hll (e.symm ▸ hi)) ne
  · intro i hi z hz hm hv ht
    apply (P.v i).property.2 _ ((M.dir z).mpr ⟨hz,hm⟩)
    intro j hj
    rw [P.act i hi] at hj
    by_cases hl : j ∈ P.L
    · exact hv j hl (mem_erase.mp hj).1
    · exact ht j (mem_sdiff.mpr ⟨(mem_erase.mp hj).2,hl⟩)
  · intro k hk i hi j hj ne z hz hz'
    rcases hz with h | h <;> rcases hz' with h' | h'
    · have e : P.v i = P.v j := M.inj _ (vmark hi) _ (vmark hj) (h.symm.trans h')
      have hzero := P.v_zero hj (P.subset hi) ne
      rw [← e] at hzero
      exact (P.v_pos hi).ne' hzero
    · exact sep hi hj hk (h.symm.trans h')
    · exact sep hj hi hk (h'.symm.trans h)
    · have e : w i k = w j k := M.inj _ (wmark hi hk) _ (wmark hj hk) (h.symm.trans h')
      have hzero := keepL hj hk hi ne
      rw [← e] at hzero
      exact wdiag hi hk hzero

end Packet

theorem Rich.sparse (hs : Rich W b) (hW : NoRay W)
    (hn : Odd n) (M : Picture n W b)
    (nb : (Fintype.card (Points W b) - n) *
      (finrank ℝ W + 1 + finrank ℝ W * (finrank ℝ W - 1)) < Fintype.card (Points W b)) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ 7 ≤ (active u).card ∧
      ∀ z ∈ M.space, weight u z = M.mass z := by
  obtain ⟨x,hx⟩ := hs.clean hW M.marks (by rw [M.count]; exact nb)
  obtain ⟨P,hP⟩ := hs.packet hW x
  obtain ⟨F, hX, hm, hL⟩ := P.frame_exists M hs hW (fun i hi => hx _ (hP i hi))
  let u : I → ℝ := fun i => if i ∈ F.L then (F.v i i)⁻¹ else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ F.L
    · simp [u, hi, (F.v_pos i hi).le]
    · simp [u, hi]
  · have hsub : F.Lᶜ ⊆ active u := fun i hi => mem_active.mpr
      (by simp [u, mem_compl.mp hi])
    have h := card_le_card hsub
    rw [card_compl, hL, hs.labels] at h
    have hd := hs.dim
    have := P.small M hs
    omega
  · intro z hz
    rw [weight_apply, ← hm, F.mass_eq hn (hX.symm ▸ hz)]
    rw [← sum_subset (subset_univ F.L) (by
      intro i _ hi
      simp [u, hi])]
    exact sum_congr rfl fun i hi => by simp [u, hi, div_eq_mul_inv, mul_comm]

theorem Near.sparse (hs : Near W b) (hW : NoRay W)
    (hr : Fintype.card I = 11) (hn : Odd n) (M : Picture n W b) (hn' : 75 ≤ n) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ 7 ≤ (active u).card ∧
      ∀ z ∈ M.space, weight u z = M.mass z := by
  apply (hs.rich hr).sparse hW hn M
  rw [hs.dim]
  have := hs.lower
  have := hs.upper
  omega

end RankCompetition.NR01.Odd.Slice
