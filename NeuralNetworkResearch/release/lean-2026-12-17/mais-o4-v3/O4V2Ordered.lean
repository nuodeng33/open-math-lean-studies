import O4V2Sublevel

/-! The final step in Theorem 3 is independent of the producer of the
  rational polynomial list. No isolated-point or simple-root premise.
  testRoots uses Polynomial.roots.toFinset; zero specializations have
  no listed roots and constant signs. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.V2
noncomputable section
open O4FirstCap Rank Set Select
open private MAIS.RealQuantifierElimination.run_eventually_eq_of_not_mem_testRoots from MAISRealQuantifierElimination

variable {ι : Type} {n m : ℕ}

def grid (t : SignTree (Option ι) Bool) (x : ι → ℝ) (l u : ℝ) : Finset ℝ :=
  insert l (insert u ((testRoots t x).filter (fun z => z ∈ Icc l u)))

def accepted (t : SignTree (Option ι) Bool) (x : ι → ℝ) (l u : ℝ) : Finset ℝ :=
  (grid t x l u).filter (fun z => t.run (fun i => Option.elim i z x) = true)

theorem mem_grid {t : SignTree (Option ι) Bool} {x : ι → ℝ} {l u z : ℝ} (h : l ≤ u)
    (hz : z ∈ grid t x l u) : z ∈ Icc l u := by
  simp only [grid,Finset.mem_insert,Finset.mem_filter] at hz
  rcases hz with rfl|rfl|⟨_,hz⟩
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩
  · exact hz

theorem least_grid (t : SignTree (Option ι) Bool) (x : ι → ℝ) {l u a : ℝ}
    (ha : IsLeast {z | z ∈ Icc l u ∧ t.run (fun i => Option.elim i z x) = true} a) :
    IsLeast (↑(accepted t x l u) : Set ℝ) a := by
  obtain ⟨⟨hal,hau⟩,hat⟩ := ha.1
  constructor
  · refine Finset.mem_filter.mpr ⟨?_,hat⟩
    simp only [grid,Finset.mem_insert,Finset.mem_filter]
    rcases hal.eq_or_lt with he|hl
    · exact Or.inl he.symm
    refine Or.inr (Or.inr ⟨?_,hal,hau⟩)
    by_contra h
    have he := MAIS.RealQuantifierElimination.run_eventually_eq_of_not_mem_testRoots t x h
    obtain ⟨r,hr,hp⟩ := Metric.eventually_nhds_iff.mp he
    have hlt : max l (a-r) < a := max_lt hl (sub_lt_self _ hr)
    obtain ⟨b,hbl,hba⟩ := exists_between hlt
    have hbr : dist b a < r := by
      rw [Real.dist_eq,abs_lt]
      have hlr := (max_lt_iff.mp hbl).2
      constructor <;> linarith
    exact hba.not_ge (ha.2 ⟨⟨(max_lt_iff.mp hbl).1.le,hba.le.trans hau⟩,(hp hbr).trans hat⟩)
  · intro b hb
    obtain ⟨hg,ht⟩ := Finset.mem_filter.mp hb
    exact ha.2 ⟨mem_grid (hal.trans hau) hg,ht⟩

def swap : Inputs → Inputs
  | none => some true
  | some true => none
  | some false => some false

def other : Table → Table
  | .leaf b => .leaf b
  | .test p next => .test (MvPolynomial.rename swap p) (fun s => other (next s))

theorem other_run (t : Table) (q h y : ℝ) :
    (other t).run (input q y h) = t.run (input q h y) := by
  have he : input q y h ∘ swap = input q h y := by
    funext i
    rcases i with _|(_|_) <;> rfl
  induction t with
  | leaf b => rfl
  | test p next ih =>
    rw [other, SignTree.run_test,SignTree.run_test,MvPolynomial.aeval_rename,he,ih]

def losses (t : Table) (n m : ℕ) (q c : ℝ) : Finset ℝ :=
  accepted t (pair q (c^2)) 0 (((m-n : ℕ) : ℝ) * variance (1-q))

def squares (t : Table) (q y : ℝ) : Finset ℝ :=
  accepted (other t) (pair q y) 0 1

#print axioms least_grid
#print axioms other_run
end
end MAIS.O4.V2
