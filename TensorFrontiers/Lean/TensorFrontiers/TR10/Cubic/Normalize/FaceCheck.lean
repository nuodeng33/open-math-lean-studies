module

public import TensorFrontiers.TR10.Cubic.Normalize.Atlas

/-! From recorded panels and two-sided triangles to genuine adjacencies. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ α : Type} [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]
    {p : κ → α → ℂ} {V : Submodule ℂ (α → ℂ)}
    {G : Graph κ δ γ} {D : Atlas κ δ γ α} {F : κ → Fin 4 → α}
    {f g : κ} {i j k : α}

abbrev Recorded (p : κ → α → ℂ) (F : κ → Fin 4 → α) : Prop :=
  ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i

abbrev TwoSided (p : κ → α → ℂ) : Prop :=
  ∀ K : Finset α, K.card = 3 → (∃ t, K ⊆ supp (p t)) →
    (univ.filter fun u => K ⊆ supp (p u)).card = 2

omit [Fintype κ] [DecidableEq κ] [Fintype α] in
theorem contains_iff (hp : Recorded p F) (f : κ) (i : α) :
    contains F f i = true ↔ p f i ≠ 0 := by
  simp only [contains, fourAny_iff, decide_eq_true_eq, hp]

omit [Fintype κ] [DecidableEq κ] [Fintype α] in
theorem misses_iff (hp : Recorded p F) (f : κ) (i : α) :
    contains F f i = false ↔ p f i = 0 := by
  rw [← Bool.not_eq_true, contains_iff hp, not_not]

omit [Fintype κ] [DecidableEq κ] in
theorem panel_ne (ht : Tetra p V) (h : Panel p f g) : f ≠ g := by
  rintro rfl
  unfold Panel at h
  rw [Finset.inter_self, ht.four] at h
  contradiction

omit [DecidableEq κ] in
theorem two_only (h2 : TwoSided p) {K : Finset α} (hK : K.card = 3)
    (hf : K ⊆ supp (p f)) (hg : K ⊆ supp (p g)) (hfg : f ≠ g)
    {u : κ} (hu : K ⊆ supp (p u)) : u = f ∨ u = g := by
  classical
  have hS : (univ.filter fun t => K ⊆ supp (p t)) = ({f,g} : Finset κ) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      rcases mem_insert.mp ht with rfl|h
      · exact mem_filter.mpr ⟨mem_univ _,hf⟩
      rw [mem_singleton.mp h]
      exact mem_filter.mpr ⟨mem_univ _,hg⟩
    rw [h2 K hK ⟨f,hf⟩, card_pair hfg]
  have h : u ∈ univ.filter fun t => K ⊆ supp (p t) := mem_filter.mpr ⟨mem_univ _,hu⟩
  rwa [hS, mem_insert, mem_singleton] at h

omit [DecidableEq κ] in
theorem triangle_zero (h2 : TwoSided p) (hfg : f ≠ g)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hK : ({i,j,k} : Finset α) ⊆ supp (p f) ∩ supp (p g))
    (u : κ) (huf : u ≠ f) (hug : u ≠ g) : p u i * p u j * p u k = 0 := by
  have hcard : ({i,j,k} : Finset α).card = 3 :=
    Finset.card_eq_three.mpr ⟨i,j,k,hij,hik,hjk,rfl⟩
  by_contra hn
  have hu : ({i,j,k} : Finset α) ⊆ supp (p u) := by
    intro a ha
    apply in_supp.mpr
    intro he
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> simp [he] at hn
  exact (two_only h2 hcard (hK.trans inter_subset_left) (hK.trans inter_subset_right)
    hfg hu).elim huf hug

omit [DecidableEq κ] in
theorem adj_of_panel (ht : Tetra p V) (h2 : TwoSided p) (h : Panel p f g) :
    Adj p f g := by
  obtain ⟨i,j,k,hij,hik,hjk,hK⟩ := Finset.card_eq_three.mp h
  have hh (a : α) (ha : a ∈ ({i,j,k} : Finset α)) : p f a ≠ 0 :=
    in_supp.mp (mem_inter.mp (hK.symm ▸ ha : a ∈ supp (p f) ∩ supp (p g))).1
  exact ⟨panel_ne ht h, i,j,k,
    mul_ne_zero (mul_ne_zero (hh i (by simp)) (hh j (by simp))) (hh k (by simp)),
    triangle_zero h2 (panel_ne ht h) hij hik hjk hK.symm.subset⟩

omit [Fintype κ] in
theorem edge_sound (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true) (e : δ) :
    Panel p (G.ends e).1 (G.ends e).2 := by
  let a := (G.ends e).1
  let b := (G.ends e).2
  have hh := he e
  simp only [edgeOk, Bool.and_eq_true, decide_eq_true_eq, fourAny_iff, fourAll_iff,
    Bool.or_eq_true, contains_iff hp] at hh
  obtain ⟨hne,j,hj⟩ := hh
  let K := supp (p a) ∩ supp (p b)
  have hl : (supp (p a)).erase (F a j) ⊆ K := by
    intro i hi
    obtain ⟨hij,hi⟩ := mem_erase.mp hi
    refine mem_inter.mpr ⟨hi, in_supp.mpr ?_⟩
    obtain ⟨k,rfl⟩ := (hp _ _).mp (in_supp.mp hi)
    exact (hj k).resolve_left (fun eq => hij (congrArg (F a) eq))
  have hlo := Finset.card_le_card hl
  rw [card_erase_of_mem (in_supp.mpr ((hp _ _).mpr ⟨j,rfl⟩)), ht.four] at hlo
  have hup : K.card < 4 := by
    by_contra! hn
    have ha : K = supp (p a) :=
      Finset.eq_of_subset_of_card_le inter_subset_left ((ht.four _).trans_le hn)
    have hb : K = supp (p b) :=
      Finset.eq_of_subset_of_card_le inter_subset_right ((ht.four _).trans_le hn)
    exact hne (ht.different (ha.symm.trans hb))
  change K.card = 3
  omega

omit [Fintype κ] in
theorem adjacent_sound (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true) (h : adjacent G D f g = true) :
    Panel p f g := by
  simp only [adjacent, fourAny_iff, links, decide_eq_true_eq] at h
  obtain ⟨j,h⟩ := h
  have hfg := edge_sound ht hp he (D.panels f j)
  rcases h with h|h <;> rw [h] at hfg
  · exact hfg
  exact hfg.symm

omit [Fintype κ] [DecidableEq κ] in
theorem miss_vertex (ht : Tetra p V) (h : Panel p f g) :
    ∃ i, p f i ≠ 0 ∧ p g i = 0 := ht.separate f g (panel_ne ht h)

omit [DecidableEq κ] in
theorem same_opposite (ht : Tetra p V) (h2 : TwoSided p) (hf : p f i ≠ 0)
    {u : κ} (hg : Panel p f g ∧ p g i = 0) (hu : Panel p f u ∧ p u i = 0) :
    u = g := by
  have hs : ((supp (p f)).erase i).card = 3 := by
    rw [card_erase_of_mem (in_supp.mpr hf), ht.four]
  apply (two_only h2 hs (erase_subset _ _) _ (panel_ne ht hg.1) _).resolve_left
    (panel_ne ht hu.1).symm
  · rw [← hg.1.outside ht hf hg.2]
    exact inter_subset_right
  rw [← hu.1.outside ht hf hu.2]
  exact inter_subset_right

omit [Fintype κ] in
theorem other_of_check (ht : Tetra p V) (hp : Recorded p F)
    (he : ∀ e, edgeOk G F e = true)
    (hf : ∀ t j, faceOk G D F t j = true) (hi : p f i ≠ 0) :
    ∃ g, (Panel p f g ∧ p g i = 0) ∧ ∃ e, G.ends e = (f,g) ∨ G.ends e = (g,f) := by
  obtain ⟨j,rfl⟩ := (hp _ _).mp hi
  let e := D.panels f j
  have hh := hf f j
  simp only [faceOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', misses_iff hp] at hh
  have h := edge_sound ht hp he e
  rcases hh with ⟨ha,hb⟩|⟨hb,ha⟩
  · refine ⟨(G.ends e).2, ⟨?_,hb⟩, e, Or.inl (Prod.ext ha rfl)⟩
    exact ha ▸ h
  refine ⟨(G.ends e).1, ⟨?_,ha⟩, e, Or.inr (Prod.ext rfl hb)⟩
  exact hb ▸ h.symm

theorem checked_opposite (ht : Tetra p V) (hp : Recorded p F) (h2 : TwoSided p)
    (he : ∀ e, edgeOk G F e = true) (hf : ∀ t j, faceOk G D F t j = true)
    (f : κ) (i : α) (hi : p f i ≠ 0) : ∃! g, Panel p f g ∧ p g i = 0 := by
  obtain ⟨g,hg,_⟩ := other_of_check ht hp he hf hi
  exact ⟨g,hg,fun _ hu => same_opposite ht h2 hi hg hu⟩

theorem checked_covers (ht : Tetra p V) (hp : Recorded p F) (h2 : TwoSided p)
    (he : ∀ e, edgeOk G F e = true) (hf : ∀ t j, faceOk G D F t j = true)
    (f g : κ) (h : Panel p f g) : ∃ e, G.ends e = (f,g) ∨ G.ends e = (g,f) := by
  obtain ⟨i,hi,hg⟩ := miss_vertex ht h
  obtain ⟨u,hu,he⟩ := other_of_check ht hp he hf hi
  rwa [same_opposite ht h2 hi ⟨h,hg⟩ hu] at he

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
