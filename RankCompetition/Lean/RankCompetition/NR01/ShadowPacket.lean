module

public import RankCompetition.NR01.ShadowSeparation

/-!
# Clean simplices in a five-dimensional slice
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

theorem FullFive.stars (hs : FullFive W b) (hW : NoRay W)
    (x : Points W b) : Nonempty (Star x) := by
  obtain ⟨D, hd⟩ := directions_of_basis hs.simple
  have he (i : I) : ∃ (y : Points W b) (j : I), i ∈ active x.val →
      j ∉ active x.val ∧ i ∉ active y.val ∧
      (∀ k ∈ active x.val, k ≠ i → k ∈ active y.val) ∧ j ∈ active y.val := by
    by_cases hi : i ∈ active x.val
    · obtain ⟨y, _, _, _, hy, hk, j, hj, hjx⟩ := hd.pivot hW x hi
      exact ⟨y, j, fun _ => ⟨hjx, hy, hk, hj⟩⟩
    · exact ⟨x, i, fun h => (hi h).elim⟩
  choose p a hp using he
  exact ⟨⟨p, a, fun i h => (hp i h).1, fun i h => (hp i h).2.1,
    fun i h => (hp i h).2.2.1, fun i h => (hp i h).2.2.2⟩⟩

namespace Packet

variable {n : ℕ} (P : Packet W b)

theorem transverse_two (M : Picture n W b) (hs : FullFive W b) (hr : Fintype.card I = 10)
    : 2 ≤ P.T.card := by
  by_contra! h
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card (s := P.U)
    (t := univ) (by rw [card_univ, hr, P.big, hs.dim]; decide)
  obtain ⟨z,hz⟩ := hs.cover (insert j P.T) ((card_insert_le _ _).trans (by omega))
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

theorem shadowFrame (M : Picture n W b) (hs : FullFive W b) (hr : Fintype.card I = 10)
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
    hasEdge := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (P.transverse_two M hs hr))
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

def Marked (M : Picture n W b) : Prop :=
  ∀ i ∈ P.L, P.v i ∈ M.marks ∧ ∀ y, Linked (P.v i) y → y ∈ M.marks

theorem shadowNormal (M : Picture n W b) (hs : FullFive W b)
    (hr : Fintype.card I = 10) (hW : NoRay W) (hn : Odd n) (clean : P.Marked M) :
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i) ∧ rising u = P.L ∧
      ∀ x : Points W b, weight u x.val = 1 := by
  obtain ⟨F,hX,hm,hL⟩ := P.shadowFrame M hs hr hW clean
  let u : I → ℝ := fun i => if i ∈ F.L then (F.v i i)⁻¹ else 0
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i ∈ F.L
    · simp [u, hi, (F.v_pos i hi).le]
    · simp [u, hi]
  · rw [← hL]
    ext i
    by_cases hi : i ∈ F.L
    · simp [u, hi, F.v_pos i hi]
    · simp [u, hi]
  · intro x
    rw [weight_apply, ← M.norm x, ← hm, F.mass_eq hn (hX.symm ▸ M.mem x)]
    rw [← sum_subset (subset_univ F.L) (by
      intro i _ hi
      simp [u, hi])]
    exact sum_congr rfl fun i hi => by simp [u, hi, div_eq_mul_inv, mul_comm]

theorem union_six (Q : Packet W b) (M : Picture n W b) (hs : FullFive W b)
    (hr : Fintype.card I = 10) (hW : NoRay W) (hn : Odd n)
    (hp : P.Marked M) (hq : Q.Marked M) (hne : P.L ≠ Q.L) :
    6 ≤ (P.L ∪ Q.L).card := by
  obtain ⟨u,hu,hup,he⟩ := P.shadowNormal M hs hr hW hn hp
  obtain ⟨v,hv,hvq,hf⟩ := Q.shadowNormal M hs hr hW hn hq
  rw [← hup,← hvq] at hne ⊢
  exact hs.normalization_union hW u v (fun x => (he x).trans (hf x).symm) hu hv hne

end Packet

end RankCompetition.NR01.Odd.Slice
