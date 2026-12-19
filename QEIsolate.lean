module

public import QEName

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}
open Filter Topology

/-- One indeterminate remains after the data have been bound. -/
def uni (p : P Unit) : Polynomial ℚ := aeval (fun _ : Unit => (Polynomial.X : Polynomial ℚ)) p

lemma uni_eval (r : ℝ) (p : P Unit) :
    Polynomial.aeval r (uni p) = aeval (fun _ => r) p := by
  let f := (Polynomial.aeval (R := ℚ) r).comp
    (aeval (R:=ℚ) (fun _ : Unit => (Polynomial.X : Polynomial ℚ)))
  have h : (f ∘ X) = (fun _ => r) := by funext i; simp [f]
  change f p = _
  rw [aeval_unique f,h]

def allPolys : SignTree Unit Bool → Finset (Polynomial ℚ)
  | .leaf _ => ∅
  | .test p f => insert (uni p) (Finset.univ.biUnion fun s => allPolys (f s))

def candidateRoots (t : SignTree Unit Bool) : Finset ℝ :=
  (allPolys t).biUnion fun p => (@Polynomial.aroots ℚ Rat.commRing p ℝ Real.commRing Real.instIsDomain realRatAlgebraCanonical).toFinset

lemma simple_root {p : P Unit} {r : ℝ} (hr : r ∉ (uni p).aroots ℝ) :
    ∀ᶠ y in 𝓝 r, sign (aeval (fun _ => y) p) = sign (aeval (fun _ => r) p) := by
  simp only [← uni_eval]
  by_cases h : uni p = 0
  · exact Eventually.of_forall fun _ => by simp [h]
  have hn : Polynomial.aeval r (uni p) ≠ 0 := fun he => hr (Polynomial.mem_aroots.mpr ⟨h,he⟩)
  rcases hn.lt_or_gt with h₁ | h₂
  · have he : ∀ᶠ y in 𝓝 r, Polynomial.aeval y (uni p) < 0 :=
      (uni p).continuous_aeval.continuousAt.eventually (gt_mem_nhds h₁)
    exact he.mono fun y hy => (sign_neg hy).trans (sign_neg h₁).symm
  have he : ∀ᶠ y in 𝓝 r, 0 < Polynomial.aeval y (uni p) :=
    (uni p).continuous_aeval.continuousAt.eventually (lt_mem_nhds h₂)
  exact he.mono fun y hy => (sign_pos hy).trans (sign_pos h₂).symm

lemma stable (t : SignTree Unit Bool) {r : ℝ} (hr : r ∉ candidateRoots t) :
    ∀ᶠ y in 𝓝 r, t.run (fun _ => y) = t.run (fun _ => r) := by
  induction t with
  | leaf => exact Eventually.of_forall fun _ => rfl
  | test p f ih =>
    have hp : r ∉ (uni p).aroots ℝ := fun he => hr (Finset.mem_biUnion.mpr
      ⟨uni p,by simp [allPolys],Multiset.mem_toFinset.mpr he⟩)
    have hs (s : SignType) : r ∉ candidateRoots (f s) := by
      intro hx
      obtain ⟨q,hq,hx⟩ := Finset.mem_biUnion.mp hx
      apply hr
      rw [candidateRoots,allPolys]
      exact Finset.mem_biUnion.mpr ⟨q,Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hq⟩),hx⟩
    filter_upwards [simple_root hp,ih (sign (aeval (fun _ => r) p)) (hs _)] with y hy h
    rw [SignTree.run_test,hy,SignTree.run_test,h]

def roots (t : SignTree Unit Bool) :=
  (candidateRoots t).filter fun y => t.run (fun _ => y) = true

lemma roots_eq (t : SignTree Unit Bool) {r : ℝ}
    (ht : ∀ z, t.run (fun _ => z) = true ↔ z = r) :
    roots t = {r} ∧ IsAlgebraic ℚ r := by
  have hr : r ∈ candidateRoots t := by
    by_contra h
    have hh : {r} ∈ 𝓝 r := by
      filter_upwards [stable t h] with y hy
      exact (ht y).mp (hy.trans ((ht r).mpr rfl))
    exact infinite_of_mem_nhds r hh (finite_singleton r)
  constructor
  · ext z
    rw [roots,Finset.mem_filter,ht,Finset.mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ hr,h⟩⟩
  obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hr
  exact ⟨q,Polynomial.mem_aroots.mp (Multiset.mem_toFinset.mp hq)⟩

/-- Finite rational-sign test for an output isolating interval. -/
def accepts (t : SignTree Unit Bool) (c : Name) : Bool :=
  let p := c.test (X () : P Unit)
  let q := Formula.ofSignTree t
  let e := Formula.and (impP p q) (impP q p)
  decide (c.poly ≠ 0) && ratRun
    (everyVec (I:=Empty) (e.rename Sum.inl)).eliminate

lemma accepts_iff (t : SignTree Unit Bool) {r : ℝ}
    (ht : ∀ z, t.run (fun _ => z) = true ↔ z = r) (c : Name) :
    accepts t c = true ↔ c.Names r := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,rat_run (fun i : Empty => i.elim),
    Formula.eliminate_correct,everyVec_iff,Formula.holds_rename,Formula.Holds,impP_iff,
    Name.test_iff,aeval_X,Formula.holds_ofSignTree]
  apply and_congr_right
  intro _
  constructor
  · intro h z
    have hs := h (fun _ => z)
    change (c.hit z → t.run (fun _ => z) = true) ∧ (t.run (fun _ => z) = true → c.hit z) at hs
    rw [ht] at hs
    exact ⟨hs.1,hs.2⟩
  intro h v
  have he : (Sum.elim v (fun i : Empty => (i.elim:ℝ))) ∘ Sum.inl = (fun _ => v ()) := by
    funext i; cases i; rfl
  rw [he,ht,h]
  exact ⟨id,id⟩

#print axioms roots_eq
#print axioms accepts_iff
end Dictionary.QE
