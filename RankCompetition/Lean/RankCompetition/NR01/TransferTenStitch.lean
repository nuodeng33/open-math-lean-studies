module

public import RankCompetition.NR01.TransferTenCochain

/-! At a vertex of degree at most two, only one three-label
star can constrain both incident values at once. Patching
that star suffices to preserve exactness after removal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.Peel
open RankCompetition.NR01.Odd.Slice

open CapGeometry

variable {A B : NineSets} {X Y Z T : Atom}

def Focus (A : NineSets) (X T : Atom) : Prop :=
  T.card = 3 ∧ ∀ Y ∈ near A X, ∀ Z ∈ near A X, Y ≠ Z → core X Y Z = T

lemma Tip.focus (h : Tip A X) (hs : Simple A) : ∃ T, Focus A X T := by
  by_cases hc : (near A X).card = 2
  · obtain ⟨Y,Z,hyz,he⟩ := card_eq_two.mp hc
    have hy : Y ∈ near A X := by rw [he];simp
    have hz : Z ∈ near A X := by rw [he];simp
    refine ⟨_,hs.three h.1 hy hz hyz,?_⟩
    intro U hu V hv hne
    rw [he,mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · contradiction
    · rfl
    · ext i; simp only [core,mem_inter];tauto
    contradiction
  have hl := h.2.1
  refine ⟨{0,1,2},by decide,fun Y hy Z hz hn => False.elim ?_⟩
  exact hn (card_le_one.mp (by omega : (near A X).card ≤ 1) Y hy Z hz)

def stitch (X : Atom) (e : EdgeLabels) (g : Atom → ℤ) : EdgeLabels :=
  fun Y Z => if Y = X then (if Z = X then 0 else -g Z)
    else if Z = X then g Y else e Y Z

variable {e : EdgeLabels} {g : Atom → ℤ}

lemma Skew.stitch (he : Skew e) (X : Atom) (g : Atom → ℤ) : Skew (Peel.stitch X e g) := by
  intro Y Z
  by_cases hy : Y = X <;> by_cases hz : Z = X <;> simp [Peel.stitch,hy,hz]
  exact he _ _

lemma stitched_at (hy : Y ≠ X) : stitch X e g X Y = -g Y := by simp [stitch,hy]

lemma stitched_away (hy : Y ≠ X) (hz : Z ≠ X) : stitch X e g Y Z = e Y Z := by
  simp [stitch,hy,hz]

lemma Primitive.stitch {f : Atom → ℤ} (h : Primitive B e f) (hn : X ∉ B) :
    Primitive B (Peel.stitch X e g) f := by
  intro Y hy Z hz hYZ
  rw [stitched_away (show Y ≠ X from fun e => hn (e ▸ hy))
    (show Z ≠ X from fun e => hn (e ▸ hz))]
  exact h Y hy Z hz hYZ

lemma Primitive.unstitch {f : Atom → ℤ} (h : Primitive B (Peel.stitch X e g) f) (hn : X ∉ B) :
    Primitive B e f := by
  intro Y hy Z hz hYZ
  rw [← stitched_away (e:=e) (g:=g) (show Y ≠ X from fun e => hn (e ▸ hy))
    (show Z ≠ X from fun e => hn (e ▸ hz))]
  exact h Y hy Z hz hYZ

lemma hits_erase (A : NineSets) (X T : Atom) :
    hits (A.erase X) T = (hits A T).erase X := by ext; simp;tauto

lemma Cycles.patch (h : Cycles A) (hs : Simple A) (hx : X ∈ A) (ht : Focus A X T)
    (he : Skew e) (hu : ∀ U : Atom, U.card = 3 → ExactOn (hits (A.erase X) U) e)
    (hg : Primitive (hits (A.erase X) T) e g) : ExactOn A (stitch X e g) := by
  apply h _ (he.stitch X g)
  intro U hU
  have hn : X ∉ hits (A.erase X) U := by simp
  by_cases hX : U ⊆ X
  · have heq : hits A U = insert X (hits (A.erase X) U) := by
      rw [hits_erase,insert_erase (mem_hits.mpr ⟨hx,hX⟩)]
    rw [heq]
    by_cases hu' : U = T
    · subst U
      apply (hg.stitch hn).insert (he.stitch X g) hn
      intro Y hy Z hz
      have hY := (mem_erase.mp (mem_hits.mp (mem_near.mp hy).1).1).1
      have hZ := (mem_erase.mp (mem_hits.mp (mem_near.mp hz).1).1).1
      rw [stitched_at hY,stitched_at hZ]
      omega
    obtain ⟨f,hf⟩ := hu U hU
    apply (hf.stitch hn).insert (he.stitch X g) hn
    intro Y hy Z hz
    obtain ⟨hY',hXY⟩ := mem_near.mp hy
    obtain ⟨hY,hYU⟩ := mem_hits.mp hY'
    obtain ⟨hZ',hXZ⟩ := mem_near.mp hz
    obtain ⟨hZ,hZU⟩ := mem_hits.mp hZ'
    have hy' : Y ∈ near A X := mem_near.mpr ⟨(mem_erase.mp hY).2,hXY⟩
    have hz' : Z ∈ near A X := mem_near.mpr ⟨(mem_erase.mp hZ).2,hXZ⟩
    by_cases hne : Y = Z
    · rw [hne]
    exact False.elim (hu' ((hs.core_eq hx hy' hz' hne hU hX hYU hZU).trans (ht.2 Y hy' Z hz' hne)))
  have heq : hits A U = hits (A.erase X) U := by
    rw [hits_erase,erase_eq_of_notMem (by simp [hX])]
  rw [heq]
  obtain ⟨f,hf⟩ := hu U hU
  exact ⟨f,hf.stitch hn⟩

lemma Cycles.erase (h : Cycles A) (hs : Simple A) (hx : Tip A X) : Cycles (A.erase X) := by
  intro e he hu
  obtain ⟨T,ht⟩ := hx.focus hs
  obtain ⟨g,hg⟩ := hu T ht.1
  obtain ⟨f,hf⟩ := h.patch hs hx.1 ht he hu hg
  exact ⟨f,(hf.sub (erase_subset X A)).unstitch (notMem_erase _ _)⟩

end RankCompetition.NR01.Odd.Ten.Peel
