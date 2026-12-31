import OddSigns
import Mathlib.Data.Finset.Card

namespace SixRows

variable {G I : Type*} [Group G]

def Signs (s : I → ℤ) : Prop := ∀ i, s i = 1 ∨ s i = -1
def FreeSigns (χ : I → Binary G) : Prop :=
  ∀ s : I → ℤ, Signs s → ∃ g, ∀ i, (χ i).read g = s i

variable [Fintype G] {χ : I → Binary G} {s : I → ℤ}

theorem pairTotal (h : Distinct χ) (hs : Signs s) (i j : I) :
    0 ≤ s i * s j * ∑ g, (χ i).read g * (χ j).read g := by
  by_cases he : i=j
  · subst j
    rw [diagonal]
    rcases hs i with e|e <;> rw [e] <;> simp
  · rw [orthogonal _ _ (h i j he),mul_zero]

theorem mismatch {x y : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1)
    (hn : x ≠ y) : 1 + x*y = 0 := by
  rcases hx with e|e <;> rcases hy with f|f <;> rw [e,f] <;> first | rfl | omega

def gate (χ : I → Binary G) (s : I → ℤ) (i : I) (g : G) : ℤ :=
  1 + s i * (χ i).read g

omit [Fintype G] in
theorem expandThree (χ : I → Binary G) (s : I → ℤ) (i j k : I) (g : G) :
    gate χ s i g * gate χ s j g * gate χ s k g =
      1 + s i * (χ i).read g + s j * (χ j).read g + s k * (χ k).read g +
      s i * s j * ((χ i).read g * (χ j).read g) +
      s i * s k * ((χ i).read g * (χ k).read g) +
      s j * s k * ((χ j).read g * (χ k).read g) +
      s i * s j * s k * ((χ i).read g * (χ j).read g * (χ k).read g) := by
  unfold gate
  ring

theorem mass (h : Distinct χ) (ho : AllOdd χ) (hs : Signs s) (i j k : I) :
    0 < ∑ g, gate χ s i g * gate χ s j g * gate χ s k g := by
  have hi (x : I) : ∑ g, (χ x).read g = 0 := by
    obtain ⟨c,hc⟩ := ho
    exact single _ ⟨c,hc x⟩
  simp only [expandThree,Finset.sum_add_distrib]
  rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
  rw [hi,hi,hi,triple ho i j k]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,mul_zero,add_zero]
  have hg : 0 < Fintype.card G := Fintype.card_pos
  have h₁ := pairTotal h hs i j
  have h₂ := pairTotal h hs i k
  have h₃ := pairTotal h hs j k
  omega

theorem hitThree (h : Distinct χ) (ho : AllOdd χ) (hs : Signs s) (i j k : I) :
    ∃ g, (χ i).read g = s i ∧ (χ j).read g = s j ∧ (χ k).read g = s k := by
  by_contra bad
  have e := mass h ho hs i j k
  refine (ne_of_gt e) (Finset.sum_eq_zero ?_)
  intro g _
  have zp (x : I) (ne : (χ x).read g ≠ s x) : gate χ s x g = 0 :=
    mismatch (hs x) ((χ x).choices g) ne.symm
  by_cases hi : (χ i).read g = s i
  · by_cases hj : (χ j).read g = s j
    · have hk : (χ k).read g ≠ s k := fun e => bad ⟨g,hi,hj,e⟩
      rw [zp k hk,mul_zero]
    · rw [zp j hj,mul_zero,zero_mul]
  · rw [zp i hi,zero_mul,zero_mul]

theorem freeSmall [Fintype I] (h : Distinct χ) (ho : AllOdd χ)
    (hc : Fintype.card I ≤ 3) : FreeSigns χ := by
  classical
  intro s hs
  change (Finset.univ : Finset I).card ≤ 3 at hc
  have run (i j k : I) (ht : ∀ x, x=i ∨ x=j ∨ x=k) : ∃ g, ∀ x, (χ x).read g = s x := by
    obtain ⟨g,hi,hj,hk⟩ := hitThree h ho hs i j k
    refine ⟨g,fun x => ?_⟩
    rcases ht x with rfl | rfl | rfl <;> assumption
  rcases show (Finset.univ : Finset I).card = 0 ∨ (Finset.univ : Finset I).card = 1 ∨
      (Finset.univ : Finset I).card = 2 ∨ (Finset.univ : Finset I).card = 3 by omega with
    h0 | h1 | h2 | h3
  · refine ⟨1,fun x => ?_⟩
    have e := Finset.mem_univ x
    rw [Finset.card_eq_zero.mp h0] at e
    exact (Finset.notMem_empty _ e).elim
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    apply run i i i
    intro x
    have e := Finset.mem_univ x
    rw [hi] at e
    exact Or.inl (Finset.mem_singleton.mp e)
  · obtain ⟨i,j,_,hij⟩ := Finset.card_eq_two.mp h2
    apply run i j j
    intro x
    have e := Finset.mem_univ x
    rw [hij] at e
    simpa only [or_self,Finset.mem_insert,Finset.mem_singleton] using e
  · obtain ⟨i,j,k,_,_,_,hijk⟩ := Finset.card_eq_three.mp h3
    apply run i j k
    intro x
    have e := Finset.mem_univ x
    rw [hijk] at e
    simpa only [Finset.mem_insert,Finset.mem_singleton] using e

end SixRows
