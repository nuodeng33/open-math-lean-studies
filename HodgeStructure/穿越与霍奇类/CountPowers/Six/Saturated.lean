import Anchor
import SlotCosts

namespace SixRows

variable {V W I J G : Type*}

theorem joinSlots {α β : Type*} (u : Multiset α) (v : Multiset β) (he : u.card = v.card) :
    ∃ t : Multiset (α × β), t.map Prod.fst = u ∧ t.map Prod.snd = v ∧ t.card = u.card := by
  have eq : u.toList.length = v.toList.length := by simpa using he
  let t : Multiset (α × β) := (u.toList.zip v.toList : List (α × β))
  have hl : t.map Prod.fst = u := by
    unfold t
    rw [Multiset.map_coe,List.map_fst_zip eq.le,Multiset.coe_toList]
  have hr : t.map Prod.snd = v := by
    unfold t
    rw [Multiset.map_coe,List.map_snd_zip eq.ge,Multiset.coe_toList]
  exact ⟨t,hl,hr,(Multiset.card_map Prod.fst t).symm.trans (congrArg _ hl)⟩

variable [Fintype I] [Fintype J] [Fintype V] [Fintype W]

def width (m : V → ℕ) (n : W → ℕ) (a : I → ℤ) (b : J → ℤ) : ℕ :=
  max (baseCost m a) (baseCost n b)

variable [DecidableEq V] [DecidableEq W] [DecidableEq I] [DecidableEq J]

def realizes (u : Multiset (Atom V I × Atom W J))
    (m : V → ℕ) (n : W → ℕ) (a : I → ℤ) (b : J → ℤ) : Prop :=
  writes (u.map Prod.fst) m a ∧ writes (u.map Prod.snd) n b

theorem pack (m : V → ℕ) (n : W → ℕ) (a : I → ℤ) (b : J → ℤ) (i : I) (j : J)
    (hp : baseCost m a % 2 = baseCost n b % 2) :
    ∃ t, realizes t m n a b ∧ t.card = width m n a b := by
  obtain ⟨u,hu,wu⟩ := extendTo m a i (le_max_left _ (baseCost n b)) (by omega)
  obtain ⟨v,hv,wv⟩ := extendTo n b j (le_max_right (baseCost m a) _) (by omega)
  obtain ⟨t,hl,hr,ht⟩ := joinSlots u v (hu.trans hv.symm)
  exact ⟨t,⟨by rwa [hl],by rwa [hr]⟩,ht.trans hu⟩

variable [Group G] {χ : I → Binary G} {ψ : J → Binary G}

theorem best (hχ : FreeSigns χ) (hψ : FreeSigns ψ)
    {m : V → ℕ} {n : W → ℕ} {a : I → ℤ} {b : J → ℤ}
    {t : Multiset (Atom V I × Atom W J)} (h : realizes t m n a b) :
    width m n a b ≤ t.card := by
  have l := optimal hχ h.1
  have r := optimal hψ h.2
  rw [Multiset.card_map] at l r
  exact max_le l r

def load (χ : I → Binary G) (m : V → ℕ) (a : I → ℤ) (g : G) : ℕ :=
  (∑ i, m i) + (response χ a g).natAbs

omit [DecidableEq V] [DecidableEq I] in
theorem loadBound (χ : I → Binary G) (m : V → ℕ) (a : I → ℤ) (g : G) :
    load χ m a g ≤ baseCost m a := Nat.add_le_add_left (bound _ _ _) _

omit [DecidableEq V] [DecidableEq I] in
theorem loadHit (hχ : FreeSigns χ) (m : V → ℕ) (a : I → ℤ) :
    ∃ g, load χ m a g = baseCost m a := by
  obtain ⟨g,hg⟩ := direct hχ a
  exact ⟨g,by simp [load,hg,baseCost]⟩

def Exact (χ : I → Binary G) (ψ : J → Binary G)
    (m : V → ℕ) (n : W → ℕ) (a : I → ℤ) (b : J → ℤ) : Prop :=
  ∃ t, realizes t m n a b ∧ t.card = width m n a b ∧
  (∀ t', realizes t' m n a b → t.card ≤ t'.card) ∧
  (∀ g, load χ m a g ≤ t.card ∧ load ψ n b g ≤ t.card) ∧
  ((∃ g, load χ m a g = t.card) ∨ ∃ g, load ψ n b g = t.card)

theorem saturated (hχ : FreeSigns χ) (hψ : FreeSigns ψ)
    (m : V → ℕ) (n : W → ℕ) (a : I → ℤ) (b : J → ℤ) (i : I) (j : J)
    (hp : baseCost m a % 2 = baseCost n b % 2) :
    Exact χ ψ m n a b := by
  obtain ⟨t,ht,he⟩ := pack m n a b i j hp
  refine ⟨t,ht,he,fun _ h => he ▸ ?_,?_,?_⟩
  · exact best hχ hψ h
  · intro g
    rw [he]
    exact ⟨(loadBound _ _ _ _).trans (le_max_left _ _),(loadBound _ _ _ _).trans (le_max_right _ _)⟩
  · rw [he,width]
    rcases le_total (baseCost m a) (baseCost n b) with h|h
    · right
      rw [max_eq_right h]
      exact loadHit hψ n b
    · left
      rw [max_eq_left h]
      exact loadHit hχ m a

variable [Fintype G]

theorem small (hχ : Distinct χ) (hψ : Distinct ψ)
    (oχ : AllOdd χ) (oψ : AllOdd ψ) (hi : Fintype.card I ≤ 3) (hj : Fintype.card J ≤ 3)
    (m : V → ℕ) (n : W → ℕ) (a : I → ℤ) (b : J → ℤ) (i : I) (j : J)
    (hp : baseCost m a % 2 = baseCost n b % 2) :
    Exact χ ψ m n a b :=
  saturated (freeSmall hχ oχ hi) (freeSmall hψ oψ hj) m n a b i j hp

end SixRows
