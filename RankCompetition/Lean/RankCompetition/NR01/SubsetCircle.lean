module

public import RankCompetition.NR01.OddPolygon
public import RankCompetition.NR01.Support

/-!
The restrictions of rows and columns to any three distinct angular
coordinates determine their whole linear spans. This does not require
consecutive indices. The proof multiplies a Laurent polynomial by z.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Module Finset
open scoped Classical
namespace RankCompetition.NR01.Restriction
open RankCompetition.NR01.Odd

variable {J : Type*} {n : ℕ}

/-- A function with at most the three frequencies -1, 0 and 1. -/
def Circular (u : J → Fin n) (w : J → ℝ) : Prop :=
  ∃ A B C : ℂ, ∀ i, 2 * (w i : ℂ) * Gon.root (u i) =
    A * Gon.root (u i) ^ 2 + B * Gon.root (u i) + C

variable {u : J → Fin n} {x y : J → ℝ}

theorem Circular.zero (u : J → Fin n) : Circular u 0 :=
  ⟨0,0,0,fun _ => by simp⟩

theorem Circular.add (hx : Circular u x) (hy : Circular u y) : Circular u (x+y) := by
  obtain ⟨a,b,c,hx⟩ := hx
  obtain ⟨a',b',c',hy⟩ := hy
  refine ⟨a+a',b+b',c+c',?_⟩
  intro i
  simp only [Pi.add_apply, Complex.ofReal_add]
  linear_combination hx i + hy i

theorem Circular.smul (hx : Circular u x) (t : ℝ) : Circular u (t • x) := by
  obtain ⟨a,b,c,hx⟩ := hx
  refine ⟨t*a,t*b,t*c,?_⟩
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  linear_combination (t : ℂ) * hx i

theorem Circular.reindex {I : Type*} (hx : Circular u x) (v : I → J) :
    Circular (u ∘ v) (x ∘ v) := by
  obtain ⟨a,b,c,h⟩ := hx
  exact ⟨a,b,c,fun i => h (v i)⟩

private theorem quad {A B C a b c : ℂ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : A*a^2+B*a+C=0) (hb : A*b^2+B*b+C=0) (hc : A*c^2+B*c+C=0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h₁ : A*(a+b)+B=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(A*(a+b)+B)=0 by
      linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr hab)
  have h₂ : A*(a+c)+B=0 := by
    apply (mul_eq_zero.mp (show (a-c)*(A*(a+c)+B)=0 by
      linear_combination ha - hc)).resolve_left (sub_ne_zero.mpr hac)
  have hA : A = 0 := (mul_eq_zero.mp (show A*(b-c)=0 by
    linear_combination h₁ - h₂)).resolve_right (sub_ne_zero.mpr hbc)
  subst A
  simp only [zero_mul,zero_add] at h₁
  subst B
  exact ⟨rfl,rfl,by simpa using ha⟩

theorem Circular.unique (hx : Circular u x) (hu : Function.Injective u)
    (s : Finset J) (hs : 3 ≤ s.card) (hz : ∀ i ∈ s, x i = 0) : x = 0 := by
  obtain ⟨A,B,C,h⟩ := hx
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp hs
  have hz' (l : J) (hl : l ∈ s) :
      A * Gon.root (u l) ^ 2 + B * Gon.root (u l) + C = 0 := by
    rw [← h l,hz l hl]
    simp
  have hin := (Gon.root_inj n).comp hu
  obtain ⟨rfl,rfl,rfl⟩ := quad (hin.ne hij) (hin.ne hik) (hin.ne hjk)
    (hz' i hi) (hz' j hj) (hz' k hk)
  funext l
  have hr : Gon.root (u l) ≠ 0 := Complex.exp_ne_zero _
  simpa [hr] using h l

theorem Circular.few [Fintype J] (hx : Circular u x)
    (hu : Function.Injective u) (hne : x ≠ 0) :
    (univ.filter fun i => x i = 0).card ≤ 2 := by
  by_contra! ht
  exact hne (hx.unique hu _ ht fun _ hi => (mem_filter.mp hi).2)

theorem circular_row (i : Fin n) : Circular id (Gon.G i) := by
  let w : ℂ := (Gon.axis i : ℂ) * Complex.I
  refine ⟨-Complex.exp w,2 * cos (theta n),-Complex.exp (-w),?_⟩
  intro j
  let z : ℂ := (Gon.ray j : ℂ) * Complex.I
  have h : Complex.exp (-z) * Complex.exp z = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  simp only [Gon.G,Complex.ofReal_sub,Complex.ofReal_cos,Complex.ofReal_add,id_eq]
  change 2 * (Complex.cos (theta n) - Complex.cos ((Gon.axis i:ℂ) + Gon.ray j)) *
    Complex.exp z = _
  rw [show Complex.cos ((Gon.axis i:ℂ) + Gon.ray j) =
      (Complex.exp w * Complex.exp z + Complex.exp (-w) * Complex.exp (-z)) / 2 by
    rw [Complex.cos, neg_mul, add_mul, neg_add,Complex.exp_add,Complex.exp_add]]
  change _ = -Complex.exp w * Complex.exp z ^ 2 +
    2 * Complex.cos (theta n) * Complex.exp z + -Complex.exp (-w)
  linear_combination -Complex.exp (-w) * h

theorem G_positive (hn : 3 ≤ n) (j : Fin n) : ∃ i, 0 < Gon.G i j := by
  obtain ⟨l,_,h⟩ := exists_mem_ne
    (show 1 < (univ : Finset (Fin n)).card by simpa using (show 1 < n by omega)) j
  obtain ⟨i,hi,_⟩ := sepRow hn h.symm
  exact ⟨i.rev,by rw [← Gon.rev_entry,Fin.rev_rev]; exact hi⟩

theorem G_separate (hn : 3 ≤ n) {i j : Fin n} (hne : i ≠ j) :
    ∃ k, 0 < Gon.G k i ∧ Gon.G k j = 0 := by
  obtain ⟨k,hk,he⟩ := sepRow hn hne
  exact ⟨k.rev,by rw [← Gon.rev_entry,Fin.rev_rev]; exact hk,by rw [← Gon.rev_entry,Fin.rev_rev]; exact he⟩

theorem G_zeros (hn : 3 ≤ n) (j : Fin n) :
    ∃ i l : Fin n, i ≠ l ∧ Gon.G i j = 0 ∧ Gon.G l j = 0 := by
  let i : Fin n := if j.val = 0 then ⟨n-1, by omega⟩ else ⟨j.val-1, by omega⟩
  refine ⟨j.rev,i.rev,?_,?_,?_⟩
  · have hne : j.val ≠ i.val := by unfold i; split <;> simp <;> omega
    intro e
    exact hne (congrArg Fin.val (by simpa using congrArg Fin.rev e : j = i))
  · rw [← Gon.rev_entry,Fin.rev_rev,zero_iff hn]
    exact Or.inl rfl
  · rw [← Gon.rev_entry,Fin.rev_rev,zero_iff hn]
    unfold incident i
    split <;> simp only <;> omega

end RankCompetition.NR01.Restriction
