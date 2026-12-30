module

public import LogRank.BracketPool

/-! Each step chooses one ray for the whole weak sign class.
The point only decides the vanishing coordinate and whether the
coefficient is zero. Thus the exponent is linear in the dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y] {A : Submodule ℝ (Y → ℝ)}

def CoversAt (S P : Finset Y) (W : Submodule ℝ (Y → ℝ)) (D : Finset (Label Y)) :=
  ∀ v ∈ W, agrees S P v → ∃ c ∈ D, Bounds S v c

private theorem trivial_cover (hz : ∀ v ∈ W, agrees S P v → v = 0)
    (A : Submodule ℝ (Y → ℝ)) (n : ℕ) :
    ∃ D ⊆ pool A n, D.card ≤ (2*S.card+1)^n ∧ CoversAt S P W D := by
  refine ⟨{stamp 0},singleton_subset_iff.mpr (blank A n),?_,?_⟩
  · rw [card_singleton]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  intro v hv ht
  rw [hz v hv ht]
  exact ⟨_,mem_singleton_self _,exact_stamp _ _⟩

private def extend (w : Y → ℝ) (D : Finset (Label Y)) :=
  D.image (join (stamp w)) ∪ D.image (join (stamp 0))

private theorem extend_size (w : Y → ℝ) (D : Finset (Label Y)) :
    (extend w D).card ≤ 2*D.card := by
  rw [extend,two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

private theorem extend_mem {D : Finset (Label Y)}
    (hw : w ∈ A) (hD : D ⊆ pool A n) : extend w D ⊆ pool A (n+1) := by
  intro b hb
  rcases mem_union.mp hb with h | h
  · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact grow hw (hD hq)
  obtain ⟨q,hq,rfl⟩ := mem_image.mp h
  exact grow A.zero_mem (hD hq)

private theorem step {D : Finset (Label Y)}
    (hw : agrees S P w) {c : ℝ} (hc : 0 ≤ c)
    (hv : agrees S P (v - c • w))
    (ht : ∃ q ∈ D, Bounds S (v - c • w) q) :
    ∃ b ∈ extend w D, Bounds S v b := by
  obtain ⟨q,hq,hb⟩ := ht
  refine ⟨join (stamp (c • w)) q,?_,?_⟩
  · rcases hc.eq_or_lt with he | he
    · rw [← he,zero_smul]
      exact mem_union_right _ (mem_image_of_mem _ hq)
    rw [scale_stamp he]
    exact mem_union_left _ (mem_image_of_mem _ hq)
  have h := assemble (exact_stamp S (c • w)) hb (pos_scale hw hc) hv
  rwa [show c • w + (v-c • w) = v by abel] at h

theorem cover (hs : separates S A) (hw : W ≤ A) (hk : finrank ℝ W ≤ k) (P : Finset Y) :
    ∃ D ⊆ pool A k, D.card ≤ (2*S.card+1)^k ∧ CoversAt S P W D := by
  induction k generalizing W with
  | zero =>
    have he : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    exact trivial_cover (by intro v hv _; simpa only [he,Submodule.mem_bot] using hv) A 0
  | succ n ih =>
    by_cases hz : ∀ v ∈ W, agrees S P v → v = 0
    · exact trivial_cover hz A _
    push Not at hz
    obtain ⟨w,h₁,h₂,hn⟩ := hz
    let T := S.filter fun j => w j ≠ 0
    have hT : T.Nonempty := by
      by_contra hh
      refine hn (hs w (hw h₁) (fun j hj => ?_))
      by_contra h
      exact hh ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
    have sub (i : T) : ∃ D ⊆ pool A n, D.card ≤ (2*S.card+1)^n ∧
        CoversAt S P (slice W i) D := by
      have ht := drop h₁ (mem_filter.mp i.property).2
      exact ih (W := slice W i) (le_trans inf_le_left hw) (by omega)
    choose B hb hB hp using sub
    refine ⟨univ.biUnion (fun i => extend w (B i)),?_,?_,?_⟩
    · intro q hq
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hq
      exact extend_mem (hw h₁) (hb i) hi
    · apply (card_biUnion_le_card_mul univ _ (2*(2*S.card+1)^n)
        (fun i _ => (extend_size ..).trans (Nat.mul_le_mul_left _ (hB i)))).trans
      rw [card_univ,Fintype.card_coe,← mul_assoc,pow_succ']
      have he : T.card ≤ S.card := card_filter_le ..
      exact Nat.mul_le_mul_right _ (by omega)
    intro v hv h
    obtain ⟨j,hj,hz,c,hc,he,hv'⟩ := pivot h h₂ (by
      obtain ⟨j,hj⟩ := hT
      exact ⟨j,mem_filter.mp hj⟩)
    let i : T := ⟨j,mem_filter.mpr ⟨hj,hz⟩⟩
    have ht : v - c • w ∈ slice W i := (sliced _).mpr ⟨W.sub_mem hv (W.smul_mem _ h₁),he⟩
    obtain ⟨q,hq,hb'⟩ := step h₂ hc hv' (hp i _ ht hv')
    exact ⟨q,mem_biUnion.mpr ⟨i,mem_univ _,hq⟩,hb'⟩

end LogRank.Bracket
