module

public import RankCompetition.NR01.ShadowCircle
public import RankCompetition.NR01.ShadowDirection

/-!
# Consecutive projected vertices of a marked simplex
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace Packet

variable {n : ℕ} (P : Packet W b) (M : Picture n W b) (F : FiveSlice W b)
  {i j k l : I}

/-- A function constant across all consecutive pairs of projected vertices
is constant on this simplex. This formulation does not choose a cut of the
cyclic order. -/
def Consecutive : Prop :=
  ∀ f : I → I, (∀ i ∈ P.L, ∀ j ∈ P.L,
    M.proj (P.v j).val = Gon.spin n * M.proj (P.v i).val → f i = f j) →
    ∀ i ∈ P.L, ∀ j ∈ P.L, f i = f j

def EndLabel (i : I) : Prop :=
  ∀ j ∈ P.L, M.proj (P.v j).val ≠ Gon.spin n * M.proj (P.v i).val

theorem same_simplex (hi : i ∈ P.L) (hk : k ∈ active (P.v i).val) (hl : k ∈ P.L) :
    F.next (P.v i) k = P.v k := by
  apply F.unique hk
  · rw [P.act k hl]
    exact notMem_erase _ _
  intro j hj hne
  rw [P.act i hi] at hj
  rw [P.act k hl]
  exact mem_erase.mpr ⟨hne,(mem_erase.mp hj).2⟩

theorem projected_ne (hm : P.Marked M) (hi : i ∈ P.L) (hj : j ∈ P.L) (ne : i ≠ j) :
    M.proj (P.v i).val ≠ M.proj (P.v j).val := by
  intro he
  have eq := M.inj _ (hm i hi).1 _ (hm j hj).1 he
  have h0 := P.v_zero hj (P.subset hi) ne
  rw [← eq] at h0
  exact (P.v_pos hi).ne' h0

theorem end_label (hn : P.L.card < n) (hm : P.Marked M) (f : I → I)
    (hf : ∀ l ∈ P.L, ∀ m ∈ P.L,
      M.proj (P.v m).val = Gon.spin n * M.proj (P.v l).val → f l = f m)
    (hi : i ∈ P.L) : ∃ j ∈ P.L, f j = f i ∧ P.EndLabel M j := by
  by_contra! h
  have h0 : 0 < n := Nat.zero_lt_of_lt hn
  let u := M.proj (P.v i).val
  have hu : u ≠ 0 := Gon.nonzero h0 (M.root _ (hm _ hi).1)
  have hp (d : ℕ) : ∃ l ∈ P.L, f l = f i ∧ M.proj (P.v l).val = Gon.spin n ^ d * u := by
    induction d with
    | zero => exact ⟨i,hi,rfl,by simp [u]⟩
    | succ d ih =>
      obtain ⟨l,hl,he,hd⟩ := ih
      have hh := h l hl he
      unfold EndLabel at hh
      push Not at hh
      obtain ⟨m,hml,hm'⟩ := hh
      refine ⟨m,hml,(hf l hl m hml hm').symm.trans he,?_⟩
      rw [hm',hd,pow_succ',mul_assoc]
  let phi (k : Fin n) := Gon.root k * u
  have hinj : Function.Injective phi :=
    fun _ _ e => Gon.root_inj n (mul_right_cancel₀ hu e)
  have hsub : univ.image phi ⊆ P.L.image (fun l => M.proj (P.v l).val) := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    obtain ⟨l,hl,_,he⟩ := hp k.val
    refine mem_image.mpr ⟨l,hl,?_⟩
    unfold phi
    rw [Gon.root_power]
    exact he
  have he := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at he
  exact hn.not_ge he

include F in
theorem points_inward (hn : 0 < n) (hc : Circular M) (hm : P.Marked M) (hu : P.Normalized)
    (hi : i ∈ P.L) (he : P.EndLabel M i) (hj : j ∈ P.L) :
    Gon.score (M.proj (P.v j).val) (Gon.spin n * M.proj (P.v i).val) <
      Gon.score (M.proj (P.v j).val) (M.proj (P.v i).val) := by
  obtain ⟨w,_,⟨k,hk,hkw,hkeep⟩,hproj⟩ := hc _ (hm _ hi).1
  have hw : F.next (P.v i) k = w := F.unique hk hkw hkeep
  rw [← hw] at hproj
  have hkt : k ∈ P.T := by
    have hku : k ∈ P.U := by
      rw [P.act i hi] at hk
      exact (mem_erase.mp hk).2
    apply mem_sdiff.mpr
    refine ⟨hku,?_⟩
    intro hl
    rw [P.same_simplex F hi hk hl] at hproj
    exact he k hl hproj
  obtain ⟨t,ht,hp⟩ := P.parallel M F hu hi hj hkt
  have hl := F.linked (P.trans_active hj hkt)
  have m1 := (hm _ hj).1
  have m2 := (hm _ hj).2 _ hl
  have hne := show M.proj (P.v j).val ≠ M.proj (F.next (P.v j) k).val from
    fun h => hl.ne (M.inj _ m1 _ m2 h)
  rw [hproj] at hp
  exact Gon.inward hn (M.root _ m1) (M.root _ m2) hne ht hp

include F in
theorem consecutive (hn : 41 ≤ n) (hc : Circular M) (hm : P.Marked M) (hu : P.Normalized) :
    P.Consecutive M := by
  have hle := card_le_card P.subset
  rw [P.big,F.full.dim] at hle
  have hsize : P.L.card < n := by omega
  have h0 : 0 < n := by omega
  intro f hf i hi j hj
  obtain ⟨l,hl,el,pl⟩ := P.end_label M hsize hm f hf hi
  obtain ⟨m,hm',em,pm⟩ := P.end_label M hsize hm f hf hj
  by_cases e : l = m
  · exact el.symm.trans ((congrArg f e).trans em)
  rcases Gon.choose_nearer h0 (M.root _ (hm _ hl).1) (M.root _ (hm _ hm').1)
      (P.projected_ne M hm hl hm' e) with h|h
  · exact ((P.points_inward M F h0 hc hm hu hl pl hm').not_ge h).elim
  exact ((P.points_inward M F h0 hc hm hu hm' pm hl).not_ge h).elim

end Packet

end RankCompetition.NR01.Odd.Slice
