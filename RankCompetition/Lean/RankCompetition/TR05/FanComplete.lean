module

public import RankCompetition.TR05.FanFill

/-!
A spanning family of rank-one kernel points fills the radial slots
left after choosing the active labels and the collision.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

variable [Fintype I] [Fintype Q] [Fintype B] {C : Chart K Q} {H : Labels I}
  {P : (Q → ℝ) →ₗ[ℝ] (B → ℝ)} {s : Finset I} {x : X I K}

theorem extra (h : s ≠ univ) (hp : P.ker ≤ Vertices.zeros C P)
    (hd : Fintype.card I + Fintype.card B ≤ Fintype.card Q)
    (v : I → Q → ℝ) :
    ∃ a, P (C.val a) = 0 ∧ C.val a ∉ Submodule.span ℝ (v '' (s : Set I)) := by
  have hl := card_lt_card (ssubset_of_subset_of_ne (subset_univ s) h)
  rw [card_univ] at hl
  have hj : finrank ℝ (Submodule.span ℝ (v '' (s : Set I))) ≤ s.card := by
    rw [← coe_image]
    exact (finrank_span_finset_le_card _).trans card_image_le
  have hf := P.finrank_range_add_finrank_ker
  have ht := Submodule.finrank_le (LinearMap.range P)
  rw [finrank_pi] at hf ht
  by_contra! hg
  have hs : Vertices.zeros C P ≤ Submodule.span ℝ (v '' (s : Set I)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl,ha⟩
    exact hg a ha
  have := (Submodule.finrank_mono (hp.trans hs)).trans hj
  omega

theorem IndependentOn.complete (ha : H.a ∈ s) (hb : H.b ∈ s)
    (h : IndependentOn C H s x) (hs : ∀ i ∈ s, P (ray C H x i) = 0)
    (hp : P.ker ≤ Vertices.zeros C P)
    (hd : Fintype.card I + Fintype.card B ≤ Fintype.card Q) :
    ∃ y : X I K, (∀ i ∈ s, y i = x i) ∧ IndependentOn C H univ y ∧
      ∀ i, P (ray C H y i) = 0 := by
  suffices hu : ∀ l, Fintype.card I ≤ s.card + l →
      ∃ y : X I K, (∀ i ∈ s, y i = x i) ∧ IndependentOn C H univ y ∧
        ∀ i, P (ray C H y i) = 0 from hu (Fintype.card I) (by omega)
  intro l
  induction l generalizing s x with
  | zero =>
    intro hl
    have he : s = univ := eq_univ_of_card s (le_antisymm (card_le_univ _) (by omega))
    subst s
    exact ⟨x,fun _ _ => rfl,h,fun i => hs _ (mem_univ i)⟩
  | succ l ih =>
    intro hl
    by_cases he : s = univ
    · subst s
      exact ⟨x,fun _ _ => rfl,h,fun i => hs _ (mem_univ i)⟩
    obtain ⟨i,hi⟩ := not_forall.mp (mt eq_univ_of_forall he)
    obtain ⟨v,hv,hn⟩ := extra he hp hd (ray C H x)
    let z := Function.update x i v
    have he' (j) (hj : j ∈ s) : z j = x j := by
      simp [z,ne_of_mem_of_not_mem hj hi]
    have hp' (j) (hj : j ∈ insert i s) : P (ray C H z j) = 0 := by
      rcases mem_insert.mp hj with rfl|hj
      · simpa [ray,z,(ne_of_mem_of_not_mem ha hi).symm,
          (ne_of_mem_of_not_mem hb hi).symm] using hv
      rw [rays_eq ha hb he' _ hj,hs _ hj]
    obtain ⟨y,hy,hu,hk⟩ := ih (mem_insert_of_mem ha) (mem_insert_of_mem hb)
      (h.extend ha hb hi hn) hp' (by rw [card_insert_of_notMem hi];omega)
    exact ⟨y,fun j hj => (hy _ (mem_insert_of_mem hj)).trans (he' j hj),hu,hk⟩

end RankCompetition.TR05.Fan
