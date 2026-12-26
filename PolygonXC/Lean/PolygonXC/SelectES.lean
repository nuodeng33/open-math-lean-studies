module

public import PolygonXC.Samples
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import Mathlib.Combinatorics.Pigeonhole

/-!
# Simultaneous monotonicity of three statistics

Label each position by the longest subsequence ending there for each of the eight
possible choices of directions. Two distinct positions differ in at least one label.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Selection

abbrev Direction := Bool × Bool × Bool

def signed (b : Bool) (x : ℝ) : ℝ := if b then x else -x

lemma signed_same {I : Type} {f : I → Fin 5 → ℝ} (b : Bool)
    (h : ∀ i, Monotone fun j => signed b (f i j)) : SameDirection f := by
  cases b
  · right
    intro i j j' hj
    exact neg_le_neg_iff.mp (h i hj)
  · exact Or.inl h

private lemma sign_choice (a b : ℝ) : ∃ d, signed d a ≤ signed d b := by
  rcases le_total a b with h | h
  · exact ⟨true, h⟩
  · exact ⟨false, neg_le_neg h⟩

variable {N : ℕ} (x y z : Fin N → ℝ)

def Agree (d : Direction) (a b : Fin N) : Prop :=
  signed d.1 (x a) ≤ signed d.1 (x b) ∧
  signed d.2.1 (y a) ≤ signed d.2.1 (y b) ∧
  signed d.2.2 (z a) ≤ signed d.2.2 (z b)

private lemma agreement (a b : Fin N) : ∃ d, Agree x y z d a b := by
  obtain ⟨d, hd⟩ := sign_choice (x a) (x b)
  obtain ⟨e, he⟩ := sign_choice (y a) (y b)
  obtain ⟨f, hf⟩ := sign_choice (z a) (z b)
  exact ⟨(d,e,f), hd, he, hf⟩

private def Ending (d : Direction) (i : Fin N) (s : Finset (Fin N)) : Prop :=
  i ∈ s ∧ (∀ a ∈ s, a ≤ i) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ≤ b → Agree x y z d a b

private lemma longest (i : Fin N) (d : Direction) :
    ∃ s, Ending x y z d i s ∧ ∀ t, Ending x y z d i t → t.card ≤ s.card := by
  classical
  let F := Finset.univ.filter (Ending x y z d i)
  have hF : F.Nonempty := by
    refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [Ending, Agree]
  obtain ⟨s, hs, hm⟩ := F.exists_max_image Finset.card hF
  exact ⟨s, (Finset.mem_filter.mp hs).2, fun t ht =>
    hm t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩

private lemma extend {i j : Fin N} {d : Direction} {s : Finset (Fin N)}
    (hs : Ending x y z d i s) (hij : i < j) (h : Agree x y z d i j) :
    Ending x y z d j (insert j s) := by
  refine ⟨Finset.mem_insert_self _ _, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact le_rfl
    · exact (hs.2.1 a ha).trans hij.le
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨le_rfl, le_rfl, le_rfl⟩
      · exact False.elim ((not_le_of_gt hij) (hab.trans (hs.2.1 b hb)))
    rcases Finset.mem_insert.mp hb with rfl | hb
    · obtain ⟨u, v, w⟩ := hs.2.2 a ha' i hs.1 (hs.2.1 a ha')
      exact ⟨u.trans h.1, v.trans h.2.1, w.trans h.2.2⟩
    · exact hs.2.2 a ha' b hb hab

lemma direction_card : Fintype.card Direction = 8 := by
  simp [Direction]

/-- Five increasing indices simultaneously monotone in three given statistics.
Equality in any of the three comparisons is allowed. -/
theorem five (hN : 65536 < N) :
    ∃ (d : Direction) (f : Fin 5 → Fin N), StrictMono f ∧
      ∀ a b, a ≤ b → Agree x y z d (f a) (f b) := by
  classical
  choose S hS hmax using longest x y z
  by_cases h : ∃ i d, 5 ≤ (S i d).card
  · obtain ⟨i, d, h⟩ := h
    let f := (S i d).orderEmbOfCardLe h
    refine ⟨d, f, f.strictMono, fun a b hab => ?_⟩
    exact (hS i d).2.2 _ ((S i d).orderEmbOfCardLe_mem h a)
      _ ((S i d).orderEmbOfCardLe_mem h b) (f.monotone hab)
  have bound (i : Fin N) (d : Direction) : (S i d).card < 5 :=
    lt_of_not_ge fun h' => h ⟨i,d,h'⟩
  let label (i : Fin N) (d : Direction) : Fin 4 :=
    ⟨(S i d).card - 1, by have := bound i d; omega⟩
  have sep {i j : Fin N} (hij : i < j) : label i ≠ label j := by
    obtain ⟨d, hd⟩ := agreement x y z i j
    have hlt := hmax j d _ (extend x y z (hS i d) hij hd)
    have hn : j ∉ S i d := fun hj => (not_le_of_gt hij) ((hS i d).2.1 j hj)
    rw [Finset.card_insert_of_notMem hn] at hlt
    have hpos := Finset.card_pos.mpr (show (S i d).Nonempty from ⟨i, (hS i d).1⟩)
    intro he
    have hv : (S i d).card - 1 = (S j d).card - 1 :=
      congrArg Fin.val (congrFun he d)
    omega
  have inj : Function.Injective label := by
    intro i j h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (sep h' h)
    · exact h'
    · exact False.elim (sep h' h.symm)
  have hcard := Fintype.card_le_of_injective label inj
  rw [Fintype.card_fun, direction_card, Fintype.card_fin, Fintype.card_fin] at hcard
  exact False.elim (not_le_of_gt hN hcard)

end PolygonXC.Selection
