import KSFullLabels

namespace KSGrid
open NineTable Finset

abbrev Selection := (p : Node) → Component p → Bool

def proper (S : Selection) :=
   (∃ p b, S p b = true) ∧ (∃ p b, S p b = false)

def respects (S : Selection) :=
   (∀ j e r, S (src e,j) (tag (src e,j) r) = true →
        S (dst e,j) (tag (dst e,j) r) = true) ∧
   (∀ i e r, S (i,dst e) (tag (i,dst e) r) = true →
        S (i,src e) (tag (i,src e) r) = true)

def bit (b : Bool) : ℤ := if b then 1 else 0

def numerator (S : Selection) (i j : V) :=
    (Fintype.card (Padding (i,j)):ℤ) * ∑ b, bit (S (i,j) b)

theorem tally (S : Selection) (i j : V) :
    numerator S i j = ∑ r : Labels, bit (S (i,j) (tag (i,j) r)) :=
  (uniform (i,j) (fun b => bit (S (i,j) b))).symm

theorem bitMono (u v : Bool) (h : u = true → v = true) : bit u ≤ bit v := by
  cases u <;> cases v <;> simp_all [bit]

theorem descends (S : Selection) (h : respects S) : NineTable.Closed (numerator S) := by
  constructor
  · intro j e
    rw [tally,tally]
    exact sum_le_sum fun r _ => bitMono _ _ (h.1 j e r)
  · intro i e
    rw [tally,tally]
    exact sum_le_sum fun r _ => bitMono _ _ (h.2 i e r)

theorem compare {I : Type*} [Fintype I] (f g : I → ℤ) (r : I)
    (h : ∀ t, f t ≤ g t) (e : f r < g r) :
    (∑ t, f t) < ∑ t, g t :=
  sum_lt_sum (fun t _ => h t) ⟨r,mem_univ r,e⟩

theorem nonconstant (S : Selection) (h : proper S) :
    ∃ i j, numerator S i j ≠ numerator S 0 0 := by
  obtain ⟨⟨⟨i,j⟩,b,hb⟩,⟨⟨k,l⟩,c,hc⟩⟩ := h
  obtain ⟨r,hr⟩ := onto (i,j) b
  obtain ⟨s,hs⟩ := onto (k,l) c
  cases e : S (0,0) (tag (0,0) r) with
  | false =>
    refine ⟨i,j,ne_of_gt ?_⟩
    rw [tally,tally]
    apply compare _ _ r
    · intro t
      rw [constantRoot t r,e]
      exact bitMono _ _ (by simp)
    · rw [hr,hb,e]
      decide
  | true =>
    refine ⟨k,l,ne_of_lt ?_⟩
    rw [tally,tally]
    apply compare _ _ s
    · intro t
      rw [constantRoot t r,e]
      exact bitMono _ _ (by simp)
    · rw [hs,hc,constantRoot s r,e]
      decide

theorem weightedStrict (S : Selection) (h : proper S) (hs : respects S) :
    total tangentSum (numerator S) < 0 :=
  strictFromMinors _ (descends S hs) (nonconstant S h)

end KSGrid
