import KSFinalRmLift

namespace KSFinal
namespace RealPairs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A width profile for one conjugate of a weight-one source.
The last two terms are the radii of additional simple factors
and the absolute central displacement. -/
def UnitWidth (a : Counts ι) (extra : ℕ) (shift : ℤ) : Prop :=
  total a + extra + shift.natAbs ≤ 1

omit [DecidableEq ι] in
theorem single_bound (a : Counts ι) (i : ι) : a i ≤ total a :=
  Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem forced_one {a : Counts ι} {i : ι} {e : ℕ} {s : ℤ}
    (h : UnitWidth a e s) (p : 1 ≤ a i) :
    a = spike i 1 ∧ e = 0 ∧ s = 0 := by
  unfold UnitWidth at h
  have := single_bound a i
  refine ⟨?_, by omega, by omega⟩
  funext j
  by_cases n : j = i
  · subst j; simp [spike]; omega
  have q : a j + a i ≤ total a := by
    calc
      _ = ∑ k ∈ ({j,i} : Finset ι), a k := by simp [n]
      _ ≤ total a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => Nat.zero_le _)
  simp [spike,n]; omega

theorem forced_pair {a b : Counts ι} {i : ι} {e f : ℕ} {s t : ℤ}
    (h : UnitWidth a e s) (k : UnitWidth b f t) (p : 2 ≤ a i + b i) :
    (a = spike i 1 ∧ e = 0 ∧ s = 0) ∧ (b = spike i 1 ∧ f = 0 ∧ t = 0) := by
  have := single_bound a i
  have := single_bound b i
  unfold UnitWidth at h k
  exact ⟨forced_one h (by omega), forced_one k (by omega)⟩

theorem forced_rectangle {a b c d : Counts ι} {i j : ι}
    {e f g l : ℕ} {s t w z : ℤ}
    (ha : UnitWidth a e s) (hb : UnitWidth b f t)
    (hc : UnitWidth c g w) (hd : UnitWidth d l z)
    (p : 2 ≤ a i + c i) (q : 2 ≤ b j + d j) :
    (a,b) = (spike i 1,spike j 1) ∧ (c,d) = (spike i 1,spike j 1) ∧
    (e,f,g,l) = (0,0,0,0) ∧ (s,t,w,z) = (0,0,0,0) := by
  obtain ⟨⟨ea, ee, es⟩, ec, eg, ew⟩ := forced_pair ha hc p
  obtain ⟨⟨eb, ef, et⟩, ed, el, ez⟩ := forced_pair hb hd q
  simp [ea,eb,ec,ed,ee,ef,eg,el,es,et,ew,ez]

end RealPairs
end KSFinal
