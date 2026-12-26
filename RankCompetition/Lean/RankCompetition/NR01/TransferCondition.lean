module

public import RankCompetition.NR01.TransferException

/-! Deletion and contraction of one exceptional set. The surviving
possibilities are always a graph, or a graph with one smaller exception. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Conflicts

variable {I V : Type*} [DecidableEq I] {A : V → Finset I} {W U : Finset V}
  {s D : Finset I} {g : Conflicts I} {i j : I}

lemma Extra.cut (h : g.Extra A W s D) (hd : 4 ≤ D.card) (hu : U ⊆ W)
    (hp : ∀ x ∈ U, i ∈ A x) :
    g.State A U (s \ g.near i) ∨ g.Extra A U (s \ g.near i) (D.erase i) := by
  let t := s \ g.near i
  have fixed (x) (hx : x ∈ U) (y) (hy : y ∈ U) (j) (hj : j ∉ t) :
      j ∈ A x ↔ j ∈ A y := by
    by_cases hs : j ∈ s
    · have he : j ∈ g.near i := by_contra fun hn => hj (mem_sdiff.mpr ⟨hs,hn⟩)
      exact ⟨fun e => (h.free _ (hu hx) i (hp x hx) j e he) ▸ hp y hy,
        fun e => (h.free _ (hu hy) i (hp y hy) j e he) ▸ hp x hx⟩
    exact h.fixed _ (hu hx) _ (hu hy) _ hs
  have hmax (x) (hx : x ∈ U) (k) (hk : k ∈ t) :
      (∃ j ∈ g.neighbors t k, j ∈ A x) ∨
      (D.erase i ⊆ t ∧ k ∈ D.erase i ∧ (D.erase i).erase k ⊆ A x) := by
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hk
    rcases h.maximal _ (hu hx) k hs with ⟨j,hj,hxj⟩|⟨hD,hxD⟩
    · obtain ⟨hj,hjs⟩ := mem_inter.mp hj
      left
      refine ⟨j,mem_inter.mpr ⟨hj,mem_sdiff.mpr ⟨hjs,?_⟩⟩,hxj⟩
      intro he
      have ht := h.free _ (hu hx) i (hp x hx) j hxj he
      subst j
      exact hn (g.symm hj)
    right
    have he : k ≠ i := by rintro rfl; exact hn (g.refl k)
    refine ⟨?_,mem_erase.mpr ⟨he,hD⟩,?_⟩
    · intro j hj
      by_cases hjk : j = k
      · exact hjk.symm ▸ hk
      obtain ⟨hji,hj⟩ := mem_erase.mp hj
      refine mem_sdiff.mpr ⟨h.inside hj,?_⟩
      intro hm
      exact hji (h.free _ (hu hx) i (hp x hx) j (hxD (mem_erase.mpr ⟨hjk,hj⟩)) hm).symm
    intro j hj
    obtain ⟨hjk,hj⟩ := mem_erase.mp hj
    exact hxD (mem_erase.mpr ⟨hjk,(mem_erase.mp hj).2⟩)
  by_cases he : D.erase i ⊆ t
  · right
    have hcard : 3 ≤ (D.erase i).card := by
      by_cases hk : i ∈ D
      · have ht := card_erase_add_one hk
        omega
      rw [erase_eq_of_notMem hk]
      omega
    refine ⟨hcard,he,fixed,fun _ hx => h.free _ (hu hx),?_,?_⟩
    · intro x hx hD
      apply h.forbid _ (hu hx)
      intro j hj
      by_cases hij : j = i
      · subst j; exact hp x hx
      exact hD (mem_erase.mpr ⟨hij,hj⟩)
    exact fun x hx k hk => (hmax x hx k hk).imp_right And.right
  left
  exact ⟨fixed,fun _ hx => h.free _ (hu hx),
    fun x hx k hk => (hmax x hx k hk).resolve_right (fun hp => he hp.1)⟩

lemma Extra.remove (h : g.Extra A W s D) (hu : U ⊆ W)
    (hp : ∀ x ∈ U, i ∉ A x) :
    g.State A U (s.erase i) ∨ (i ∉ D ∧ g.Extra A U (s.erase i) D) := by
  have hf (x) (hx : x ∈ U) (y) (hy : y ∈ U) (k) (hk : k ∉ s.erase i) :
      k ∈ A x ↔ k ∈ A y := by
    by_cases he : k = i
    · simp [he,hp x hx,hp y hy]
    exact h.fixed _ (hu hx) _ (hu hy) k (fun hv => hk (mem_erase.mpr ⟨he,hv⟩))
  have hm (x) (hx : x ∈ U) (k) (hk : k ∈ s.erase i) :
      (∃ j ∈ g.neighbors (s.erase i) k, j ∈ A x) ∨
      (i ∉ D ∧ k ∈ D ∧ D.erase k ⊆ A x) := by
    obtain ⟨hne,hk⟩ := mem_erase.mp hk
    rcases h.maximal _ (hu hx) k hk with ⟨j,hj,hxj⟩|⟨hD,he⟩
    · have hn : j ≠ i := by rintro rfl;exact hp _ hx hxj
      exact Or.inl ⟨j,mem_inter.mpr ⟨(mem_inter.mp hj).1,
        mem_erase.mpr ⟨hn,(mem_inter.mp hj).2⟩⟩,hxj⟩
    exact Or.inr ⟨fun hi => hp _ hx (he (mem_erase.mpr ⟨hne.symm,hi⟩)),hD,he⟩
  by_cases hd : i ∈ D
  · exact Or.inl ⟨hf,fun _ hx => h.free _ (hu hx),
      fun x hx k hk => (hm x hx k hk).resolve_right (fun hu => hu.1 hd)⟩
  right
  refine ⟨hd,h.big,?_,hf,fun _ hx => h.free _ (hu hx),fun _ hx => h.forbid _ (hu hx),?_⟩
  · exact fun _ hk => mem_erase.mpr ⟨fun e => hd (e ▸ hk),h.inside hk⟩
  exact fun x hx k hk => (hm x hx k hk).imp_right And.right

lemma Extra.missing (h : g.Extra A W s D) (hi : i ∈ D) (hu : U ⊆ W)
    (hp : ∀ x ∈ U, i ∉ A x) : g.State A U (s.erase i) :=
  (h.remove hu hp).resolve_right (fun h => h.1 hi)

def Prior (g : Conflicts I) (A : V → Finset I) (s : Finset I) :=
  ∀ (W' : Finset V) (t E : Finset I), t.card < s.card → g.Extra A W' t E →
    4*W'.card ≤ budget (t.card+1)

lemma Extra.branch (h : g.Extra A W s D) (hr : Reversible A) (ih : g.Prior A s)
    (hd : 4 ≤ D.card) (hi : i ∈ s) (hu : U ⊆ W) (hp : ∀ x ∈ U, i ∈ A x)
    {d : ℕ} (hn : d ≤ (g.neighbors s i).card) :
    4*U.card ≤ budget (s.card-d+1) := by
  have hb : 4*U.card ≤ budget ((s \ g.near i).card+1) := by
    rcases h.cut hd hu hp with hg|hg
    · exact budget_from_graph (hg.bound hr)
    exact ih _ _ _ (g.drop_lt hi) hg
  rw [drop_card] at hb
  exact hb.trans (budget_mono (by omega))

lemma Extra.reject (h : g.Extra A W s D) (hr : Reversible A) (ih : g.Prior A s)
    (hi : i ∈ s) (hu : U ⊆ W) (hp : ∀ x ∈ U, i ∉ A x) :
    4*U.card ≤ budget s.card := by
  have he := card_erase_add_one hi
  rw [← he]
  rcases h.remove hu hp with hg|⟨_,hg⟩
  · exact budget_from_graph (hg.bound hr)
  exact ih _ _ _ (by omega) hg

end RankCompetition.NR01.Transfer.Conflicts
