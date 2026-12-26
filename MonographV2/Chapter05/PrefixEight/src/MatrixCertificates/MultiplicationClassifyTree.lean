module

public import MatrixCertificates.MultiplicationSparseSymbolic
public import MatrixCertificates.MultiplicationRank32Membership
public import MatrixCertificates.MultiplicationHighStrip

@[expose] public section

/-! Sound branching calculus for degree 32. A leaf may be admitted to one of
the three full charts or excluded by a nonzero polynomial relation. Branch
relations are multiplied at each finite split. -/
namespace MultiplicationBudget.Classify32
open Polynomial MultiplicationBudget.Normal Symbolic SparseGate
noncomputable section

def FullChart (p : ℝ[X]) : Prop :=
  ∃ s : Rank32.Shape, ∃ weights : Fin 35→ℝ,
    p=Rank32.wire s (fun j=>C (weights j)) X

abbrev Relation := MvPolynomial (Fin 33) ℝ
def recorded (q : Relation) (p : ℝ[X]) := MvPolynomial.eval (fun i : Fin 33=>p.coeff i) q = 0

def Accounts {α : Type} (bs : Basis α) (ds : List ℕ) (n : ℕ) : Prop :=
  ∃ q : Relation, q ≠ 0 ∧ ∀ (u : α→ℝ) (V : Space ℝ) (p : ℝ[X]),
    Compatible (spec u bs) ds → V ≤ spanList (spec u bs) →
    Computes V n p → p.natDegree=32 → FullChart p ∨ recorded q p

def Branch {α : Type} (bs : Basis α) (ds : List ℕ) (n i j : ℕ) : Prop :=
  ∃ q : Relation, q≠0 ∧ ∀ (u : α→ℝ) (xs ys : List ℝ) (V : Space ℝ) (p : ℝ[X]),
    xs.length=i-1 → ys.length=j-1 → Compatible (spec u bs) ds →
    V ≤ spanList ((Normal.factor (spec u bs) i xs*Normal.factor (spec u bs) j ys)::spec u bs) →
    Computes V n p → p.natDegree=32 → FullChart p ∨ recorded q p

theorem gate_split {α : Type} {bs : Basis α} {ds : List ℕ} {n : ℕ}
    (h : ∀ i j, i ≤ j → j ≤ bs.length → Branch bs ds n i j) : Accounts bs ds (n+1) := by
  classical
  let Ix := Fin (bs.length+1)
  have choices (s : Ix×Ix) : Branch bs ds n s.1 s.2 := by
    by_cases ord : s.1.val≤s.2.val
    · exact h _ _ ord (Nat.le_of_lt_succ s.2.isLt)
    · obtain ⟨q,hq,ok⟩ := h s.2 s.1 (Nat.lt_of_not_ge ord).le (Nat.le_of_lt_succ s.1.isLt)
      refine ⟨q,hq,?_⟩
      intro u xs ys V p hx hy comp inc prog deg
      exact ok u ys xs V p hy hx comp (by simpa only [mul_comm] using inc) prog deg
  choose qs hn hv using choices
  refine ⟨∏ j,qs j,Finset.prod_ne_zero_iff.mpr (fun i _=>hn i),?_⟩
  intro u V p comp inc prog deg
  cases prog with
  | @gate _ _ _ f g hf hg rest =>
    obtain ⟨i,hi,a,b,xs,hx,ef⟩ := repr_factor (inc hf)
    obtain ⟨j,hj,c,d,ys,hy,eg⟩ := repr_factor (inc hg)
    have sub := include_product hi hj a b c d xs ys ef eg
    rw [length_spec] at hi hj
    let s : Ix×Ix := (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
    rcases hv s u xs ys _ p hx hy comp ((sup_le_sup_right inc _).trans sub) rest deg with good|rel
    · exact Or.inl good
    · right
      unfold recorded at rel ⊢
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ s) rel

theorem raw_step {α : Type} {bs : Basis α} {ds : List ℕ} {n i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (grow : ds.getLast?.getD 0<PivotCount.deg ds ⟨i,j⟩)
    (next : Accounts (addGate bs i j) (ds++[PivotCount.deg ds ⟨i,j⟩]) n) :
    Branch bs ds n i j := by
  obtain ⟨q,hq,hv⟩ := next
  refine ⟨q,hq,?_⟩
  intro u xs ys V p hx hy comp inc prog deg
  obtain ⟨w,he⟩ := gate_reproduces bs i j u xs ys hx hy
  apply hv w V p _ _ prog deg
  · rw [he]
    exact comp.product_compat (by simpa only [length_spec] using hi)
      (by simpa only [length_spec] using hj) xs ys grow
  · rwa [he]

theorem sparse_step {α : Type} {bs : Basis α} {ds : List ℕ} {n i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (grow : ds.getLast?.getD 0<PivotCount.deg ds ⟨i,j⟩)
    (next : Accounts (sparseGate bs ds i j) (ds++[PivotCount.deg ds ⟨i,j⟩]) n) :
    Branch bs ds n i j := by
  obtain ⟨q,hq,hv⟩ := next
  refine ⟨q,hq,?_⟩
  intro u xs ys V p hx hy comp inc prog deg
  have hi' : i ≤ (spec u bs).length := by simpa only [length_spec] using hi
  have hj' : j ≤ (spec u bs).length := by simpa only [length_spec] using hj
  obtain ⟨w,a,ha,he⟩ := sparseGate_reproduces bs ds u comp hi hj xs ys
  have dp := comp.product_degree hi' hj' xs ys
  apply hv w V p _ _ prog deg
  · rw [he,←dp]
    exact subtract_old_compatible comp ((comp.factor_spec hi' xs).1.mul (comp.factor_spec hj' ys).1) ha (dp ▸ grow)
  · rw [he]
    exact inc.trans (preserve_old ha)

theorem too_small {α : Type} {bs : Basis α} {ds : List ℕ} {n i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length)
    (bound : 2^n * max (ds.getLast?.getD 0) (PivotCount.deg ds ⟨i,j⟩) < 32) :
    Branch bs ds n i j := by
  refine ⟨1,one_ne_zero,?_⟩
  intro u xs ys V p hx hy comp inc prog deg
  have hi' : i ≤ (spec u bs).length := by simpa only [length_spec] using hi
  have hj' : j ≤ (spec u bs).length := by simpa only [length_spec] using hj
  have d := comp.product_degree hi' hj' xs ys
  have b := remaining_bound prog _ (by
    intro z hz
    obtain ⟨v,hold,a,ha,he⟩ := Submodule.mem_sup.mp (inc hz)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
    rw [←he]
    exact (natDegree_add_le ..).trans (max_le_max (comp.span_degree_le hold)
      ((natDegree_smul_le ..).trans d.le)))
  omega

/-- A strictly growing last product of degree above 32 cannot contribute to
a degree-32 output unless an earlier generator already has degree 32. -/
theorem overshoots {α : Type} {bs : Basis α} {ds : List ℕ} {i j : ℕ}
    (hi : i≤bs.length) (hj : j≤bs.length) (old : ds.getLast?.getD 0 < 32)
    (new : 32 < PivotCount.deg ds ⟨i,j⟩) : Branch bs ds 0 i j := by
  refine ⟨1,one_ne_zero,?_⟩
  intro u xs ys V p hx hy comp inc prog ep
  cases prog with
  | finish hp =>
    have cm:=comp.product_compat (by simpa only [length_spec] using hi)
      (by simpa only [length_spec] using hj) xs ys (old.trans new)
    rcases List.mem_append.mp (cm.span_degree_mem (inc hp)) with h|h
    · have := comp.mem_le_last h;omega
    · have := List.mem_singleton.mp h;omega

private theorem terminal_relation {α : Type} [Fintype α] (bs : Basis α)
    (size : Fintype.card α + (1+bs.length)<33) :
    ∃ q : Relation, q≠0 ∧ ∀ (u : α→ℝ) (p : ℝ[X]), p ∈ spanList (spec u bs) → recorded q p := by
  classical
  let e := Fintype.equivFin (Out α bs.length)
  let m := Fintype.card (Out α bs.length)
  have limit : m <33 := by simpa [m,Out,Nat.add_assoc] using size
  obtain ⟨q,hq,van⟩ := Dimension.chart_relation limit (fun i : Fin 33=>
    MvPolynomial.rename e ((finalPoly bs).coeff i))
  refine ⟨q,hq,?_⟩
  intro u p hp
  obtain ⟨w,hw⟩ := output_reproduces bs u p hp
  have h := van (w ∘ e.symm)
  change MvPolynomial.eval (fun i : Fin 33=>MvPolynomial.eval (w ∘ e.symm)
    (MvPolynomial.rename e ((finalPoly bs).coeff (i:ℕ)))) q = 0 at h
  simp only [MvPolynomial.eval_rename,Function.comp_def,Equiv.symm_apply_apply] at h
  simpa only [recorded,←hw,Polynomial.coeff_map] using h

theorem small_leaf {α : Type} [Fintype α] (bs : Basis α) (ds : List ℕ)
    (size : Fintype.card α + (1+bs.length)<33) : Accounts bs ds 0 := by
  obtain ⟨q,hq,van⟩ := terminal_relation bs size
  refine ⟨q,hq,?_⟩
  intro u V p _ inc prog hd
  cases prog with | finish hp => exact Or.inr (van _ _ (inc hp))

def genericCost : ℕ → ℕ → ℕ
  | 0,l=>1+l
  | n+1,l=>2*(l-1)+genericCost n (l+1)

/-- A low-parameter family followed by arbitrary gates. No echelon, degree,
or sortedness assumption is needed on the initial generating list. -/
theorem generic_budget (n : ℕ) : ∀ {α : Type} [Fintype α] (bs : Basis α),
    Fintype.card α + genericCost n bs.length < 33 →
    ∃ q : Relation, q≠0 ∧ ∀ (u : α→ℝ) (V : Space ℝ) (p : ℝ[X]),
      V ≤ spanList (spec u bs) → Computes V n p → recorded q p := by
  classical
  induction n with
  | zero =>
    intro α _ bs size
    obtain ⟨q,hq,van⟩ := terminal_relation bs size
    refine ⟨q,hq,?_⟩
    intro u V p inc prog
    cases prog with | finish hp => exact van _ _ (inc hp)
  | succ n ih =>
    intro α _ bs size
    let Ix := Fin (bs.length+1)
    have children (s : Ix×Ix) :
        ∃ q : Relation, q≠0 ∧ ∀ (w : New α s.1 s.2→ℝ) (V : Space ℝ) (p : ℝ[X]),
        V ≤ spanList (spec w (addGate bs s.1 s.2)) → Computes V n p → recorded q p := by
      apply ih
      have lhs : (addGate bs s.1 s.2).length=bs.length+1 := by simp [addGate,liftBasis]
      rw [lhs]
      have hi := s.1.isLt
      have hj := s.2.isLt
      change s.1.val < bs.length+1 at hi
      change s.2.val < bs.length+1 at hj
      simp only [New,Fintype.card_sum,Fintype.card_fin]
      rw [genericCost] at size
      omega
    choose qs hn vals using children
    refine ⟨∏s,qs s,Finset.prod_ne_zero_iff.mpr fun i _=>hn i,?_⟩
    intro u V p inc prog
    cases prog with
    | @gate _ _ _ f g hf hg rest =>
      obtain ⟨i,hi,a,b,xs,hx,ef⟩ := repr_factor (inc hf)
      obtain ⟨j,hj,c,d,ys,hy,eg⟩ := repr_factor (inc hg)
      have sub := include_product hi hj a b c d xs ys ef eg
      rw [length_spec] at hi hj
      obtain ⟨w,ew⟩ := gate_reproduces bs i j u xs ys hx hy
      let s : Ix×Ix := (⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩)
      have hv := vals s w _ p (by
        change _ ≤ spanList (spec w (addGate bs i j))
        rw [ew]
        exact (sup_le_sup_right inc _).trans sub) rest
      unfold recorded at hv ⊢
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ s) hv

end
end MultiplicationBudget.Classify32
