module

public import HistoryIndex.Redundant

/-! Actual witnesses separating repeated degrees from redundant products. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

variable {U : State} {j a b : ℕ} {f g : Poly} {P : State → Poly → Prop}

/-- Insert f*g in the actual prefix state, then read X^32. The predicate
P tests that product against the state before the insertion. -/
def Realized (j a b : ℕ) (P : State → Poly → Prop) :=
  ∃ (U : State) (f g : Poly), Step j a b U f g ∧ P U (f*g) ∧
    Reaches (extend U (f*g)) (doubles (2^j) (5-j)) (X^32)

theorem Realized.program (h : Realized j a b P) :
    ∃ (l r : Program) (f g : Poly), history l=doubles 1 j ∧ history r=doubles (2^j) (5-j) ∧
      f.natDegree=a ∧ g.natDegree=b ∧ history (l ++ (f,g)::r)=delayed j a b ∧
      P (finalState (inputs ℝ) l) (f*g) ∧ Evaluates (l ++ (f,g)::r) (X^32) := by
  obtain ⟨V,f,g,step,property,W,run,out⟩ := h
  obtain ⟨l,hl,cl,sl⟩ := step.pre.program
  obtain ⟨r,hr,cr,sr⟩ := run.program
  refine ⟨l,r,f,g,hl,hr,step.da,step.db,?_,by rw [sl]; exact property,legal_append cl ?_,?_⟩
  · change history (l ++ _) = doubles 1 j ++ (a,b)::doubles (2^j) (5-j)
    simp only [history,List.map_append,List.map_cons,step.da,step.db,min_eq_left step.ord,
      max_eq_right step.ord]
    rw [←hl,←hr]
    rfl
  · rw [sl]
    exact ⟨step.left,step.right,cr⟩
  rw [state_append,sl,finalState]
  exact sr.symm ▸ out

theorem Step.realize (step : Step j a b U f g) (hj : j≤5) (top : (X^(2^j) : Poly)∈U)
    (property : P U (f*g)) : Realized j a b P := by
  have high : (X^(2^j) : Poly) ∈ extend U (f*g) := Submodule.mem_sup_left top
  obtain ⟨W,run,mem⟩ := powers_preserved high (5-j)
  have eq : 2^(5-j)*2^j = (32:ℕ) := Nat.pow_sub_mul_pow 2 hj
  exact ⟨U,f,g,step,property,W,run,by have h := mem _ le_rfl; rwa [eq] at h⟩

theorem Fits.monomials (ok : Fits j a b) :
    ∃ U, Step j a b U (X^a) (X^b) ∧ ∀ i≤j, (X^(2^i) : Poly)∈U := by
  have hx : (X^1 : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
  obtain ⟨U,left,powers⟩ := powers_preserved hx j
  simp only [mul_one] at powers
  have mem {d : ℕ} (h : Available j d) : (X^d : Poly)∈U := by
    rcases h with rfl|⟨i,hi,rfl⟩
    · exact left.le (Submodule.subset_span (by simp))
    exact powers i hi
  exact ⟨U,⟨left,mem ok.left,mem ok.right,natDegree_X_pow _,natDegree_X_pow _,ok.ord⟩,powers⟩

abbrev Old (j a b : ℕ) := Realized j a b (fun U z => z ∈ U)

abbrev NewDirection (j a b : ℕ) := Realized j a b (fun U z => z ∉ U)

theorem old_iff (ok : Fits j a b) :
    Old j a b ↔ a=0 ∨ a=b ∧ a+b≤2^j := by
  constructor
  · rintro ⟨_,_,_,st,mem,_⟩
    exact st.old_necessary mem
  intro h
  obtain ⟨U,st,powers⟩ := ok.monomials
  apply st.realize ok.pos (powers j le_rfl)
  rcases h with rfl|⟨rfl,low⟩
  · exact st.constant
  by_cases zero : a=0
  · subst a
    exact st.constant
  obtain ⟨i,_,rfl⟩ := ok.left.resolve_left zero
  change X^(2^i) * X^(2^i) ∈ U
  rw [←pow_add,←two_mul,←pow_succ']
  apply powers
  rw [←Nat.pow_le_pow_iff_right (by decide : 1<2),pow_succ',two_mul]
  exact low

/-- At any permitted repeated height from four onwards, use X^a and
X^a+X. Removing X^(2a) leaves degree a+1 strictly between powers. -/
theorem repeated_new (ok : Fits j a a) (hi : 1<a) (low : a+a≤2^j) :
    NewDirection j a a := by
  obtain ⟨U,st,powers⟩ := ok.monomials
  have hx : (X:Poly)∈U := st.pre.le (Submodule.subset_span (by simp))
  have degree : (X^a+X : Poly).natDegree=a := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hi :
      (X:Poly).natDegree<(X^a:Poly).natDegree),natDegree_X_pow]
  have next : Step j a a U (X^a) (X^a+X) :=
    ⟨st.pre,st.left,U.add_mem st.left hx,st.da,degree,le_rfl⟩
  apply next.realize ok.pos (powers j le_rfl)
  intro mem
  obtain ⟨i,_,di⟩ := ok.left.resolve_left (by omega)
  have ij : i+1≤j := by
    rw [←Nat.pow_le_pow_iff_right (by decide : 1<2),pow_succ',two_mul,←di]
    exact low
  have sq : (X^a*X^a : Poly) ∈ U := by
    rw [←pow_add,←two_mul,di,←pow_succ']
    exact powers _ ij
  have remain : (X^(a+1) : Poly) ∈ U := by
    simpa [mul_add,pow_succ] using U.sub_mem mem sq
  exact between_powers st.pre di
    (by rw [natDegree_X_pow]; omega : a<(X^(a+1) : Poly).natDegree)
    (by rw [natDegree_X_pow]; omega) remain

theorem new_iff (ok : Extra j a b) :
    NewDirection j a b ↔ 0<a ∧ 1<b := by
  constructor
  · rintro ⟨_,_,_,st,mem,_⟩
    exact st.new_necessary ok mem
  rintro ⟨pos,high⟩
  by_cases old : a=b ∧ a+b≤2^j
  · obtain ⟨rfl,low⟩ := old
    exact repeated_new ok.toFits high low
  obtain ⟨U,st,powers⟩ := ok.toFits.monomials
  exact st.realize ok.pos (powers j le_rfl) (fun h => old ((st.old_necessary h).resolve_left pos.ne'))

end
end MultiplicationBudget.Histories.Index
