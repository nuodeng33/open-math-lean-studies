import FermatTateLarge

namespace FermatTate
noncomputable section

abbrev Labels := Finset ℕ

def thirteen : Labels :=
  {12,15,20,21,28,33,35,39,44,51,52,55,57}

def Watch (p : ℕ) (K : Labels) : Prop :=
  11 ≤ p ∨ (p = 7 ∧ 3 ∈ K ∧ 4 ∈ K ∧ 5 ∈ K)

def Triangular (C : ℕ → Labels → Labels → ℤ) : Prop :=
  (∀ p J K, (p ∉ J ∨ ¬ K ⊆ J.erase p) → C p J K = 0) ∧
  (∀ p J, p ∈ J → C p J (J.erase p) = 1)

def Boundary (D : Finset Labels) : Prop :=
  ∃ C : ℕ → Labels → Labels → ℤ, Triangular C ∧
    ∀ p K, Watch p K → Odd (∑ J ∈ D, C p J K) →
      ∃ T : Labels, K ⊆ T ∧ (∀ q ∈ T, Name q) ∧ Profile p T

def Apex (D : Finset Labels) (J : Labels) : Prop :=
  J ∈ D ∧ ∀ L ∈ D, J ⊆ L → L = J

theorem apex_exists {D : Finset Labels} {I : Labels} (h : I ∈ D) :
    ∃ J, I ⊆ J ∧ Apex D J := by
  let e := D.filter (fun J => I ⊆ J)
  have h0 : I ∈ e := Finset.mem_filter.mpr ⟨h,Finset.Subset.refl I⟩
  obtain ⟨J,hj,hc⟩ := Finset.exists_max_image e Finset.card ⟨_,h0⟩
  obtain ⟨hjd,hij⟩ := Finset.mem_filter.mp hj
  refine ⟨J,hij,hjd,?_⟩
  intro L hl hjl
  have he : L ∈ e := Finset.mem_filter.mpr ⟨hl,Finset.Subset.trans hij hjl⟩
  exact (Finset.eq_of_subset_of_card_le hjl (hc L he)).symm

theorem apex_profile {D : Finset Labels} {J : Labels} {p : ℕ}
    (hd : Boundary D) (hj : Apex D J) (hp : p ∈ J) (hw : Watch p (J.erase p)) :
    ∃ T : Labels, J.erase p ⊆ T ∧ (∀ q ∈ T, Name q) ∧ Profile p T := by
  obtain ⟨C,⟨hz,h1⟩,hf⟩ := hd
  apply hf p (J.erase p) hw
  rw [Finset.sum_eq_single_of_mem J hj.1]
  · rw [h1 p J hp]
    exact odd_one
  intro L hl hne
  apply hz
  by_cases e : p ∈ L
  · right
    intro hs
    apply hne
    apply hj.2 L hl
    intro q hq
    by_cases he : q = p
    · exact he.symm ▸ e
    · exact (Finset.mem_erase.mp (hs (Finset.mem_erase.mpr ⟨he,hq⟩))).2
  · exact Or.inl e


theorem funnel_card {p : ℕ} {T : Labels} (h : Funnel p T) : T.card ≤ 2 := by
  have hb (a b : ℕ) (e : T ⊆ {a,b}) : T.card ≤ 2 := by
    refine (Finset.card_le_card e).trans ?_
    exact (Finset.card_insert_le a {b}).trans (by simp)
  rcases h with ⟨_,h1|h1⟩ | ⟨_,h1⟩ | ⟨_,h1⟩
  · exact hb _ _ h1
  · exact hb _ _ h1
  · exact hb _ _ h1
  · exact (Finset.card_le_card h1).trans (by simp)

theorem funnel_pair {p q : ℕ} {T : Labels} (h : Funnel p T) (hq : q ∈ T) :
    p*q ∈ thirteen := by
  rcases h with ⟨rfl,h1|h1⟩ | ⟨rfl,h1⟩ | ⟨e,h1⟩
  · have hm := h1 hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide
  · have hm := h1 hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide
  · have hm := h1 hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> decide
  · have hm := Finset.mem_singleton.mp (h1 hq)
    subst q
    rcases e with rfl | rfl <;> decide

theorem small_pair {p q : ℕ} (hp : p ∈ ({3,4,5,7}:Labels))
    (hq : q ∈ ({3,4,5,7}:Labels)) (hne : p ≠ q) :
    p*q ∈ thirteen := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hq
  rcases hp with rfl|rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl|rfl <;>
    first | decide | exact (hne rfl).elim

end
end FermatTate
