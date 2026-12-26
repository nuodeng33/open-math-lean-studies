module

public import MAISO45ClippedArea
public import MAISO45StripArithmetic
public import MAISO45SymbolicCuts

@[expose] public section

/-! # A symbolic evaluator for affine-clipped polynomial squares -/

open Set SignType
open MAIS.PolynomialBranches MAIS.O45ClippedArea MAIS.O45StripArithmetic MAIS.O45SymbolicCuts

namespace MAIS.O45ClipBranch

noncomputable section

structure Guard (ι : Type*) where
  a : Expr ι
  b : Expr ι
  c : Expr ι
  strict : Bool

def Guard.real {ι : Type*} (env : ι → ℝ) (g : Guard ι) : Constraint :=
  ⟨g.a.eval env, g.b.eval env, g.c.eval env, g.strict⟩

def guardsAt {ι : Type*} (env : ι → ℝ) (guards : List (Guard ι)) : Finset Constraint := by
  classical
  exact (guards.map (Guard.real env)).toFinset

def admissibleSign (lower : Bool) : SignType := if lower then 1 else -1

private def orders (lower : Bool) (a b : ℝ) : Prop := if lower then a ≤ b else b ≤ a

private theorem orders_refl (lower : Bool) (a : ℝ) : orders lower a a := by
  cases lower <;> simp [orders]

private theorem orders_trans (lower : Bool) {a b c : ℝ}
    (hab : orders lower a b) (hbc : orders lower b c) : orders lower a c := by
  cases lower <;> simp only [orders, Bool.false_eq_true, ite_false, ite_true] at *
  · exact hbc.trans hab
  · exact hab.trans hbc

private theorem order_of_sign {lower : Bool} {a b : ℝ} (h : sign (b-a) = admissibleSign lower) :
    orders lower a b := by
  cases lower
  · simp only [admissibleSign, Bool.false_eq_true, ite_false, sign_eq_neg_one_iff, sub_neg] at h
    exact h.le
  · simp only [admissibleSign, ite_true, sign_eq_one_iff, sub_pos] at h
    exact h.le

private theorem order_of_not_sign {lower : Bool} {a b : ℝ} (h : sign (b-a) ≠ admissibleSign lower) :
    orders lower b a := by
  cases lower
  · simp only [admissibleSign, Bool.false_eq_true, ite_false, ne_eq, sign_eq_neg_one_iff, sub_neg, not_lt] at h
    exact h
  · simp only [admissibleSign, ite_true, ne_eq, sign_eq_one_iff, sub_pos, not_lt] at h
    exact h

def Guard.bound {ι : Type*} (g : Guard ι) : Expr ι × Expr ι :=
  (-g.a / g.b, -g.c / g.b)

private def evalLine {ι : Type*} (env : ι → ℝ) (L : Expr ι × Expr ι) : Line :=
  (L.1.eval env, L.2.eval env)

@[simp] private theorem evalLine_bound {ι : Type*} (env : ι → ℝ) (g : Guard ι) :
    evalLine env g.bound = (g.real env).bound := by
  simp [evalLine, Guard.bound, Guard.real, Constraint.bound]

def lineAt {ι : Type*} (L : Expr ι × Expr ι) (mid : Expr ι) : Expr ι :=
  L.1 * mid + L.2

@[simp] private theorem eval_lineAt {ι : Type*} (env : ι → ℝ) (L : Expr ι × Expr ι) (mid : Expr ι) :
    (lineAt L mid).eval env = lineValue (evalLine env L) (mid.eval env) := by
  simp [lineAt, evalLine, lineValue]

def selectBound {ι : Type*} (lower : Bool) (mid : Expr ι) :
    List (Guard ι) → (Expr ι × Expr ι) → SignTree ι (Expr ι × Expr ι)
  | [], best => .leaf best
  | g :: gs, best => g.b.signTree.bind fun slope =>
    if slope = admissibleSign lower then
      (lineAt g.bound mid - lineAt best mid).signTree.bind fun comparison =>
        selectBound lower mid gs (if comparison = admissibleSign lower then g.bound else best)
    else selectBound lower mid gs best

private def acceptableBounds {ι : Type*} (lower : Bool) (env : ι → ℝ) (guards : List (Guard ι)) : Set Line :=
  { L | ∃ g ∈ guards, sign (g.b.eval env) = admissibleSign lower ∧ L = (g.real env).bound }

private theorem selectBound_spec {ι : Type*} (env : ι → ℝ) (lower : Bool) (mid : Expr ι)
    (gs : List (Guard ι)) (best : Expr ι × Expr ι) :
    let result := evalLine env ((selectBound lower mid gs best).run env)
    result ∈ insert (evalLine env best) (acceptableBounds lower env gs) ∧
      ∀ L ∈ insert (evalLine env best) (acceptableBounds lower env gs),
        orders lower (lineValue L (mid.eval env)) (lineValue result (mid.eval env)) := by
  induction gs generalizing best with
  | nil =>
    simp [selectBound, acceptableBounds, orders_refl]
  | cons g gs ih =>
    simp only [selectBound, SignTree.run_bind, Expr.run_signTree]
    have heq : acceptableBounds lower env (g :: gs) =
        if sign (g.b.eval env) = admissibleSign lower then
          insert (evalLine env g.bound) (acceptableBounds lower env gs)
        else acceptableBounds lower env gs := by
      ext L
      simp only [acceptableBounds, Set.mem_ofPred_eq, List.mem_cons]
      split_ifs with hh
      · simp only [Set.mem_insert_iff, evalLine_bound]
        constructor
        · rintro ⟨q, rfl | hq, hq', rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨q, hq, hq', rfl⟩
        · rintro (rfl | ⟨q, hq, hq', rfl⟩)
          · exact ⟨g, Or.inl rfl, hh, rfl⟩
          · exact ⟨q, Or.inr hq, hq', rfl⟩
      · constructor
        · rintro ⟨q, rfl | hq, hq', rfl⟩
          · exact (hh hq').elim
          · exact ⟨q, hq, hq', rfl⟩
        · rintro ⟨q, hq, hq', rfl⟩
          exact ⟨q, Or.inr hq, hq', rfl⟩
    by_cases hg : sign (g.b.eval env) = admissibleSign lower
    · rw [heq, ite_eq_left hg, ite_eq_left hg]
      simp only [SignTree.run_bind, Expr.run_signTree, Expr.eval_sub, eval_lineAt]
      split_ifs with hb
      · obtain ⟨hm, hmax⟩ := ih g.bound
        refine ⟨Set.mem_insert_of_mem _ hm, fun L hL => ?_⟩
        rcases Set.mem_insert_iff.mp hL with rfl | hL
        · exact orders_trans lower (order_of_sign hb) (hmax _ (Set.mem_insert _ _))
        · exact hmax _ hL
      · obtain ⟨hm, hmax⟩ := ih best
        refine ⟨?_, fun L hL => ?_⟩
        · rcases Set.mem_insert_iff.mp hm with he | hm
          · exact Set.mem_insert_iff.mpr (Or.inl he)
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hm)
        · rcases Set.mem_insert_iff.mp hL with rfl | hL
          · exact hmax _ (Set.mem_insert _ _)
          · rcases Set.mem_insert_iff.mp hL with rfl | hL
            · exact orders_trans lower (order_of_not_sign hb) (hmax _ (Set.mem_insert _ _))
            · exact hmax _ (Set.mem_insert_of_mem _ hL)
    · simpa only [heq, ite_eq_right hg] using ih best

private theorem lowerLines_eq {ι : Type*} (env : ι → ℝ) (gs : List (Guard ι)) :
    (lowerLines (guardsAt env gs) : Set Line) = insert (0,0) (acceptableBounds true env gs) := by
  classical
  ext L
  simp only [lowerLines, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    guardsAt, List.mem_toFinset, List.mem_map, Set.mem_insert_iff, acceptableBounds, Set.mem_ofPred_eq,
    admissibleSign, ite_true, sign_eq_one_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_, ⟨⟨g,hg,rfl⟩,hb⟩,rfl⟩
    exact ⟨g,hg,hb,rfl⟩
  · rintro ⟨g,hg,hb,rfl⟩
    exact ⟨g.real env, ⟨⟨g,hg,rfl⟩,hb⟩, rfl⟩

private theorem upperLines_eq {ι : Type*} (env : ι → ℝ) (gs : List (Guard ι)) :
    (upperLines (guardsAt env gs) : Set Line) = insert (0,1) (acceptableBounds false env gs) := by
  classical
  ext L
  simp only [upperLines, Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    guardsAt, List.mem_toFinset, List.mem_map, Set.mem_insert_iff, acceptableBounds, Set.mem_ofPred_eq,
    admissibleSign, Bool.false_eq_true, ite_false, sign_eq_neg_one_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_, ⟨⟨g,hg,rfl⟩,hb⟩,rfl⟩
    exact ⟨g,hg,hb,rfl⟩
  · rintro ⟨g,hg,hb,rfl⟩
    exact ⟨g.real env, ⟨⟨g,hg,rfl⟩,hb⟩, rfl⟩

private theorem lower_spec {ι : Type*} (env : ι → ℝ) (mid : Expr ι) (gs : List (Guard ι)) :
    let L := evalLine env ((selectBound true mid gs (0,0)).run env)
    L ∈ lowerLines (guardsAt env gs) ∧ ∀ F ∈ lowerLines (guardsAt env gs),
      lineValue F (mid.eval env) ≤ lineValue L (mid.eval env) := by
  simpa only [← Finset.mem_coe, lowerLines_eq, evalLine, Expr.eval_zero, orders, ite_true]
    using selectBound_spec env true mid gs (0,0)

private theorem upper_spec {ι : Type*} (env : ι → ℝ) (mid : Expr ι) (gs : List (Guard ι)) :
    let U := evalLine env ((selectBound false mid gs (0,1)).run env)
    U ∈ upperLines (guardsAt env gs) ∧ ∀ F ∈ upperLines (guardsAt env gs),
      lineValue U (mid.eval env) ≤ lineValue F (mid.eval env) := by
  simpa only [← Finset.mem_coe, upperLines_eq, evalLine, Expr.eval_zero, Expr.eval_one, orders,
    Bool.false_eq_true, ite_false] using selectBound_spec env false mid gs (0,1)

def checkVertical {ι : Type*} (mid : Expr ι) : List (Guard ι) → SignTree ι Bool
  | [] => .leaf true
  | g :: gs => g.b.signTree.bind fun slope =>
    if slope = 0 then
      (g.a * mid + g.c).signTree.bind fun s =>
        if (if g.strict then s = 1 else s ≠ -1) then checkVertical mid gs else .leaf false
    else checkVertical mid gs

private theorem checkVertical_spec {ι : Type*} (env : ι → ℝ) (mid : Expr ι) (gs : List (Guard ι)) :
    (checkVertical mid gs).run env = true ↔ verticalOK (guardsAt env gs) (mid.eval env) := by
  classical
  have hg (guards : List (Guard ι)) : verticalOK (guardsAt env guards) (mid.eval env) ↔
      ∀ g ∈ guards, g.b.eval env = 0 → (g.real env).accepts (g.a.eval env * mid.eval env + g.c.eval env) := by
    unfold verticalOK
    simp only [guardsAt, List.mem_toFinset, List.mem_map]
    constructor
    · intro h g hmem
      exact h (g.real env) ⟨g,hmem,rfl⟩
    · rintro h G ⟨g,hmem,rfl⟩
      exact h g hmem
  rw [hg]
  induction gs with
  | nil => simp [checkVertical]
  | cons g gs ih =>
    simp only [checkVertical, SignTree.run_bind, Expr.run_signTree, sign_eq_zero_iff, List.forall_mem_cons]
    by_cases hb : g.b.eval env = 0
    · rw [ite_eq_left hb, SignTree.run_bind, Expr.run_signTree, Expr.eval_add, Expr.eval_mul]
      simp only [hb, true_implies]
      have ha :
          (if g.strict then sign (g.a.eval env * mid.eval env + g.c.eval env) = 1
            else sign (g.a.eval env * mid.eval env + g.c.eval env) ≠ -1) ↔
            (g.real env).accepts (g.a.eval env * mid.eval env + g.c.eval env) := by
        cases hs : g.strict <;>
          simp [hs, Guard.real, Constraint.accepts, sign_eq_neg_one_iff, sign_eq_one_iff]
      rw [if_congr ha rfl rfl]
      split_ifs with hp <;> simp [hp, ih]
    · simp [hb, ih]

def stripTree {ι : Type*} (gs : List (Guard ι)) (terms : List (Term ι))
    (left right : Expr ι) : SignTree ι (Expr ι) :=
  let mid := (left + right) / (1 + 1)
  (selectBound true mid gs (0,0)).bind fun L =>
    (selectBound false mid gs (0,1)).bind fun U =>
      (checkVertical mid gs).bind fun vertical =>
        if vertical then
          (lineAt U mid - lineAt L mid).signTree.bind fun height =>
            if height = -1 then .leaf 0 else .leaf (integrateTerms terms L U left right)
        else .leaf 0

private theorem stripTree_correct {ι : Type*} (env : ι → ℝ) (gs : List (Guard ι)) (terms : List (Term ι))
    (left right : Expr ι) (hlr : left.eval env < right.eval env)
    (hcuts : ∀ t ∈ criticalCuts (guardsAt env gs), t ∉ Ioo (left.eval env) (right.eval env)) :
    ((stripTree gs terms left right).run env).eval env =
      stripIntegral (guardsAt env gs) (polynomial terms env) (left.eval env) (right.eval env) := by
  classical
  let mid : Expr ι := (left + right) / (1 + 1)
  let LS := (selectBound true mid gs (0,0)).run env
  let US := (selectBound false mid gs (0,1)).run env
  let L := evalLine env LS
  let U := evalLine env US
  have hm : mid.eval env = (left.eval env + right.eval env)/2 := by simp [mid, one_add_one_eq_two]
  have hlo := lower_spec env mid gs
  have hup := upper_spec env mid gs
  have hlo' : ∀ F ∈ lowerLines (guardsAt env gs), lineValue F ((left.eval env + right.eval env)/2) ≤
      lineValue L ((left.eval env + right.eval env)/2) := by
    simpa only [hm] using hlo.2
  have hup' : ∀ F ∈ upperLines (guardsAt env gs), lineValue U ((left.eval env + right.eval env)/2) ≤
      lineValue F ((left.eval env + right.eval env)/2) := by
    simpa only [hm] using hup.2
  rw [stripIntegral_eq_of_extrema _ _ hlr hcuts hlo.1 hup.1 hlo' hup']
  have he : (integrateTerms terms LS US left right).eval env =
      polynomialIntegral (slicePolynomial (polynomial terms env) (linePolynomial L) (linePolynomial U))
        (left.eval env) (right.eval env) := by
    rw [eval_integrateTerms]
    change (∫ x in left.eval env..right.eval env,
      ∫ y in (linePolynomial L).eval x..(linePolynomial U).eval x, (polynomial terms env).value x y) = _
    simp_rw [integral_polynomial_slice_eq, integral_polynomial_eq]
  have hvc := checkVertical_spec env mid gs
  simp only [stripTree, SignTree.run_bind]
  change ((if (checkVertical mid gs).run env = true then
    (lineAt US mid - lineAt LS mid).signTree.bind fun height =>
      if height = -1 then .leaf 0 else .leaf (integrateTerms terms LS US left right)
    else .leaf 0).run env).eval env = stripFromExtrema (guardsAt env gs) (polynomial terms env)
      (left.eval env) (right.eval env) L U
  by_cases hv : verticalOK (guardsAt env gs) (mid.eval env)
  · rw [ite_eq_left (hvc.mpr hv)]
    simp only [SignTree.run_bind, Expr.run_signTree, Expr.eval_sub, eval_lineAt,
      sign_eq_neg_one_iff, sub_neg, stripFromExtrema, ← hm, hv, true_and]
    by_cases hl : lineValue (evalLine env LS) (mid.eval env) ≤ lineValue (evalLine env US) (mid.eval env)
    · simp [hl, not_lt.mpr hl, he, L, U]
    · simp [lt_of_not_ge hl, L, U]
  · rw [ite_eq_right (hvc.not.mpr hv)]
    simp [stripFromExtrema, ← hm, hv]

private def evalCoefficients {ι : Type*} (env : ι → ℝ) (c : Expr ι × Expr ι × Expr ι) : ℝ × ℝ × ℝ :=
  (c.1.eval env, c.2.1.eval env, c.2.2.eval env)

private theorem eval_candidateAbscissae {ι : Type*} (env : ι → ℝ) (cs : List (Expr ι × Expr ι × Expr ι)) :
    (candidateAbscissae cs).map (Expr.eval env) = candidateAbscissae (cs.map (evalCoefficients env)) := by
  let symbolic : List (Expr ι × Expr ι) := (0,0) :: (0,1) ::
    cs.map (fun g => (-g.1/g.2.1,-g.2.2/g.2.1))
  let real : List Line := (0,0) :: (0,1) ::
    (cs.map (evalCoefficients env)).map (fun g => (-g.1/g.2.1,-g.2.2/g.2.1))
  have hlines : symbolic.map (evalLine env) = real := by
    simp [symbolic, real, evalLine, evalCoefficients, List.map_map, Function.comp_def]
  change ((cs.map fun g => -g.2.2/g.1) ++
      symbolic.flatMap (fun F => symbolic.map fun G => -(G.2-F.2)/(G.1-F.1))).map (Expr.eval env) =
    ((cs.map (evalCoefficients env)).map fun g => -g.2.2/g.1) ++
      real.flatMap (fun F => real.map fun G => -(G.2-F.2)/(G.1-F.1))
  rw [List.map_append, ← hlines]
  simp [List.map_flatMap, List.flatMap_map, List.map_map, evalLine, evalCoefficients, Function.comp_def]

def cuts {ι : Type*} (gs : List (Guard ι)) : SignTree ι (List (Expr ι)) :=
  sortInterior (candidateAbscissae (gs.map fun g => (g.a,g.b,g.c)))

private theorem cuts_spec {ι : Type*} (env : ι → ℝ) (gs : List (Guard ι)) :
    let xs := ((cuts gs).run env).map (Expr.eval env)
    xs.Pairwise (· < ·) ∧ (∀ t ∈ xs, t ∈ Ioo (0 : ℝ) 1) ∧
      ∀ t ∈ criticalCuts (guardsAt env gs), t ∈ Ioo (0 : ℝ) 1 → t ∈ xs := by
  classical
  let cs := gs.map fun g => (g.a,g.b,g.c)
  have hs := sortInterior_correct env (candidateAbscissae cs)
  refine ⟨hs.1, fun t ht => (hs.2 t |>.mp ht).2, ?_⟩
  intro t ht hI
  have hcoeff (g : Constraint) (hg : g ∈ guardsAt env gs) :
      (g.a,g.b,g.c) ∈ cs.map (evalCoefficients env) := by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hg)
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨h,hh,rfl⟩, rfl⟩
  apply (hs.2 t).mpr
  rw [eval_candidateAbscissae]
  exact ⟨criticalCuts_mem_candidateAbscissae (guardsAt env gs) _ hcoeff ht, hI⟩

def strips {ι : Type*} (gs : List (Guard ι)) (terms : List (Term ι))
    (left right : Expr ι) : List (Expr ι) → SignTree ι (Expr ι)
  | [] => stripTree gs terms left right
  | a :: xs => (stripTree gs terms left a).bind fun first =>
    (strips gs terms a right xs).bind fun more => .leaf (first + more)

private theorem strips_correct {ι : Type*} (env : ι → ℝ) (gs : List (Guard ι)) (terms : List (Term ι))
    (left right : Expr ι) (xs : List (Expr ι))
    (hlr : left.eval env < right.eval env)
    (horder : (xs.map (Expr.eval env)).Pairwise (· < ·))
    (hinside : ∀ t ∈ xs.map (Expr.eval env), t ∈ Ioo (left.eval env) (right.eval env))
    (hcover : ∀ t ∈ criticalCuts (guardsAt env gs), t ∈ Ioo (left.eval env) (right.eval env) →
      t ∈ xs.map (Expr.eval env)) :
    ((strips gs terms left right xs).run env).eval env =
      sumStrips (guardsAt env gs) (polynomial terms env) (left.eval env) (right.eval env)
        (xs.map (Expr.eval env)) := by
  induction xs generalizing left with
  | nil =>
    apply stripTree_correct env gs terms left right hlr
    intro t ht hi
    exact List.not_mem_nil (hcover t ht hi)
  | cons a xs ih =>
    simp only [List.map_cons] at horder hinside hcover ⊢
    obtain ⟨hahead, htail⟩ := List.pairwise_cons.mp horder
    have ha := hinside (a.eval env) List.mem_cons_self
    have hfirst : ∀ t ∈ criticalCuts (guardsAt env gs), t ∉ Ioo (left.eval env) (a.eval env) := by
      intro t ht hi
      rcases List.mem_cons.mp (hcover t ht ⟨hi.1, hi.2.trans ha.2⟩) with he | hm
      · exact hi.2.ne he
      · exact hi.2.not_gt (hahead t hm)
    have hins (t) (ht : t ∈ xs.map (Expr.eval env)) : t ∈ Ioo (a.eval env) (right.eval env) :=
      ⟨hahead t ht, (hinside t (List.mem_cons_of_mem _ ht)).2⟩
    have hc (t) (ht : t ∈ criticalCuts (guardsAt env gs)) (hi : t ∈ Ioo (a.eval env) (right.eval env)) :
        t ∈ xs.map (Expr.eval env) :=
      (List.mem_cons.mp (hcover t ht ⟨ha.1.trans hi.1, hi.2⟩)).resolve_left hi.1.ne'
    simp only [strips, SignTree.run_bind, SignTree.run_leaf, Expr.eval_add, sumStrips]
    rw [stripTree_correct env gs terms left a ha.1 hfirst, ih a ha.2 htail hins hc]

/-- Symbolic integration of a polynomial restricted by finitely many affine
guards on the unit square. All decisions use polynomial signs. -/
def squareTree {ι : Type*} (gs : List (Guard ι)) (terms : List (Term ι)) : SignTree ι (Expr ι) :=
  (cuts gs).bind (strips gs terms 0 1)

theorem squareTree_correct {ι : Type*} (env : ι → ℝ) (gs : List (Guard ι)) (terms : List (Term ι)) :
    ((squareTree gs terms).run env).eval env =
      squareIntegral (guardsAt env gs) (polynomial terms env) := by
  obtain ⟨hs, hin, hc⟩ := cuts_spec env gs
  simp only [squareTree, SignTree.run_bind]
  have h0 : (0 : Expr ι).eval env = 0 := Expr.eval_zero env
  have h1 : (1 : Expr ι).eval env = 1 := Expr.eval_one env
  rw [strips_correct env gs terms 0 1 _ (by simp) hs (by simpa only [h0,h1] using hin)
    (by simpa only [h0,h1] using hc), h0, h1, ← squareIntegral_eq]
  exact (sumStrips_eq _ _ le_rfl le_rfl zero_lt_one _ hs hin hc).symm

/-- Flip an affine predicate, swapping its open and closed boundaries. -/
def Guard.complement {ι : Type*} (g : Guard ι) : Guard ι := ⟨-g.a, -g.b, -g.c, !g.strict⟩

@[simp] theorem Guard.real_complement {ι : Type*} (env : ι → ℝ) (g : Guard ι) :
    g.complement.real env = (g.real env).complement := by
  simp [Guard.real, Guard.complement, Constraint.complement]

def maskedGuards {ι α : Type*} [Fintype α] (guards : α → Guard ι)
    (mask : α → Bool) : List (Guard ι) :=
  (Finset.univ : Finset α).toList.map fun i => if mask i then guards i else (guards i).complement

private theorem guardsAt_masked {ι α : Type*} [Fintype α] (env : ι → ℝ) (guards : α → Guard ι)
    (mask : α → Bool) :
    guardsAt env (maskedGuards guards mask) = orientedGuards (fun i => (guards i).real env) mask := by
  classical
  ext g
  simp only [guardsAt, maskedGuards, orientedGuards, List.mem_toFinset, List.map_map, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, Finset.mem_image, Function.comp_apply]
  apply exists_congr
  intro i
  cases mask i <;> simp

/-- Evaluate the finite case distinction of the masked kernel integral in
the same arithmetic as the square subroutine. -/
def maskedSquareTree {ι α : Type*} [Fintype α] [DecidableEq α] (guards : α → Guard ι)
    (terms : (α → Bool) → List (Term ι)) : SignTree ι (Expr ι) :=
  (SignTree.sequenceFinite fun mask => squareTree (maskedGuards guards mask) (terms mask)).bind
    fun values => .leaf (sumList ((Finset.univ : Finset (α → Bool)).toList.map values))

theorem maskedSquareTree_correct {ι α : Type*} [Fintype α] [DecidableEq α] (env : ι → ℝ)
    (guards : α → Guard ι) (terms : (α → Bool) → List (Term ι)) :
    ((maskedSquareTree guards terms).run env).eval env =
      maskedSquareIntegral (fun i => (guards i).real env) (fun mask => polynomial (terms mask) env) := by
  classical
  simp only [maskedSquareTree, SignTree.run_bind, SignTree.run_sequenceFinite, SignTree.run_leaf,
    eval_sumList, List.map_map]
  rw [maskedSquareIntegral, Finset.sum_map_toList]
  apply Finset.sum_congr rfl
  intro mask _
  simp only [Function.comp_apply, squareTree_correct, guardsAt_masked]


end

end MAIS.O45ClipBranch

#print axioms MAIS.O45ClipBranch.squareTree_correct

#print axioms MAIS.O45ClipBranch.maskedSquareTree_correct
