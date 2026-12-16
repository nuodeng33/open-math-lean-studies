import O4V2Numerator
import O4V2Thresholds

/-! §5. An actual *single* producer for both ordered-root rules.
For each signed piece we specialize the lower-degree stationarity system,
test one and the same root with all weak and strict guards in its nonradical
finite algebra, disjoin over the finitely many pieces/signs and only then
remove the one-sided perturbation parameter. -/
open scoped BigOperators Classical Topology
open MvPolynomial Filter Set SignType
open MAIS.PolynomialBranches
namespace MAIS.O4.V2.Assembly
noncomputable section
open Physical QR Decision Cells Rank O4FirstCap
variable {n m : ℕ} {q h y δ : ℝ}

abbrev β := Option Inputs
abbrev κ := Option β
def a (m : ℕ) := T m + 7
def b (m : ℕ) := 2*T m + 3

def weights (m : ℕ) : κ → Expr β
  | none => .inv (.polynomial (C ((a m : ℚ)+1) * X none ^ b m))
  | some i => .polynomial (X i)

def atδ (q h y δ : ℝ) : β → ℝ := fun i => Option.elim i δ (input q h y)
def θ (m : ℕ) (q h y δ : ℝ) : κ → ℝ := fun i => Expr.eval (atδ q h y δ) (weights m i)
def Q : K κ := X (.some (.some (.some false)))
def H : K κ := X (.some (.some (.some true)))
def Y : K κ := X (.some (.some none))
def E : K κ := X (.some none)
@[simp] theorem Qval (m : ℕ) : aeval (θ m q h y δ) Q = q := by rw [Q,aeval_X]; simp [θ,weights,Expr.eval,atδ,input,pair]
@[simp] theorem Hval (m : ℕ) : aeval (θ m q h y δ) H = h := by rw [H,aeval_X]; simp [θ,weights,Expr.eval,atδ,input,pair]
@[simp] theorem Yval (m : ℕ) : aeval (θ m q h y δ) Y = y := by rw [Y,aeval_X]; simp [θ,weights,Expr.eval,atδ,input]
@[simp] theorem Eval (m : ℕ) : aeval (θ m q h y δ) E = δ := by rw [E,aeval_X]; simp [θ,weights,Expr.eval,atδ]
theorem Wval (m : ℕ) : θ m q h y δ none = (((a m : ℝ)+1)*δ^b m)⁻¹ := by
  simp [θ,weights,Expr.eval,atδ]
open Diamond in
theorem diff_small {ι : Type} (p : P κ ι) (i : ι) {a : ℕ} (hd : p.totalDegree ≤ a) :
    (pderiv i p).totalDegree ≤ a-1 := by
  rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro v hv
  rw [pderiv_monomial]
  by_cases hz : v i = 0
  · simp [hz]
  have hh : head 1 i ≤ v := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
  have he : wt (v - head 1 i) + 1 = wt v := by
    exact (congrArg (fun z => wt (v - head 1 i) + z) (wt_head 1 i).symm).trans ((wt_add _ _).symm.trans (congrArg wt (tsub_add_cancel_of_le hh)))
  have ha : wt v ≤ a := (le_totalDegree hv).trans hd
  exact (totalDegree_monomial_le _ _).trans (show wt (v-head 1 i) ≤ a-1 by omega)

abbrev Chart (n m : ℕ) := Leaf κ (Coord n m)

def equation (c : Chart n m) (i : Coord n m) : P κ (Coord n m) :=
  C (X none) * pderiv i c.body

theorem small (c : Chart n m) (hc : c.body.totalDegree ≤ T m + 6) (i : Coord n m) :
    (equation c i).totalDegree < a m := by
  refine (totalDegree_mul _ _).trans_lt ?_
  rw [totalDegree_C,zero_add]
  exact (diff_small _ i hc).trans_lt (by unfold a; omega)

theorem equation_spec (c : Chart n m) (i : Coord n m) :
    MvPolynomial.map (setting (weights m) (atδ q h y δ)) (equation c i) =
    Patch.rhs (atθ (θ m q h y δ) c.body) (a m) (δ ^ b m) i := by
  change atθ (θ m q h y δ) (equation c i) = _
  rw [equation,atθ_mul,Patch.rhs,atθ,map_C]
  change C (aeval (θ m q h y δ) (X none)) * atθ _ _ = _
  rw [aeval_X,Wval]; simp only [atθ,pderiv_map]

abbrev Guards (c : Chart n m) := Fin c.guards.length ⊕ (Unit ⊕ Bool)

def tests (s : Bool) (c : Chart n m) : Guards c → P κ (Coord n m)
  | .inl i => c.guards.get i
  | .inr (.inl _) => sphere Q n m
  | .inr (.inr false) => C (side κ s) * common κ n m
  | .inr (.inr true) => c.body + -(C (E ^ b m) * ∑ j : Coord n m, (MvPolynomial.X j : P κ (Coord n m)) ^ (a m+1))

def admissible (c : Chart n m) (r : Guards c → SignType) : Bool :=
  decide ((∀ i, r (.inl i) ≠ -1) ∧ r (.inr (.inl ())) = 1 ∧
    r (.inr (.inr false)) = 1 ∧ r (.inr (.inr true)) = 1)

def passes (s : Bool) (c : Chart n m) (q h y δ : ℝ) (x : Coord n m → ℝ) : Prop :=
  active c (θ m q h y δ) x ∧ 0 < R q (ofChart x) ∧ 0 < Witness.sign s * D (ofChart x) ∧
  0 < val c.body (θ m q h y δ) x - δ ^ b m * ∑ j, x j ^ (a m+1)

theorem guards (s : Bool) (c : Chart n m) (x : Coord n m → ℝ) :
    admissible c (Trace.pattern (fun j => MvPolynomial.map (setting (weights m)
      (atδ q h y δ)) (tests s c j)) x) = true ↔ passes s c q h y δ x := by
  change admissible c (fun j => sign (val (tests s c j) (θ m q h y δ) x)) = true ↔ _
  simp only [admissible,decide_eq_true_eq,tests,ne_eq,sign_eq_neg_one_iff,not_lt,sign_eq_one_iff,
    sphere_val,Qval,val_mul,val_C,side_val,common_val,val_add,val_neg,val_sum,val_pow,val_X,
    map_pow,Eval,passes,sub_eq_add_neg]
  apply and_congr_left'
  constructor
  · intro hval g hg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hg
    exact hval i
  · intro ha i
    exact ha _ (List.get_mem _ i)

def select (s : Bool) (c : Chart n m) (hc : c.body.totalDegree ≤ T m+6) :=
  Decision.compile (weights m) (equation c) (small c hc) (tests s c) (admissible c)

theorem select_spec (s : Bool) (c : Chart n m) (hc : c.body.totalDegree ≤ T m+6) :
    (select s c hc).run (atδ q h y δ) = true ↔
    ∃ x : Coord n m → ℝ,
      (∀ i, x i ^ a m = aeval x (Patch.rhs (atθ (θ m q h y δ) c.body) (a m) (δ ^ b m) i)) ∧
      passes s c q h y δ x := by
  rw [select,compile_correct,valid]
  simp only [equation_spec,guards]

def score (s : Bool) (q h y δ : ℝ) : (Coord n m → ℝ) → ℝ :=
  Witness.score (R q ∘ ofChart) (D ∘ ofChart) (objective (1-q) ∘ ofChart)
    (J ∘ ofChart) (fun z => F h z ∘ ofChart) y (T m) s δ

theorem score_spec (s : Bool) (x : Coord n m → ℝ) :
    score s q h y δ x = base q h y δ s x - δ ^ b m * ∑ j, x j ^ (a m+1) := by
  simp only [score,Witness.score,Witness.penalty,Function.comp_apply,base,J_chart,b,a]

structure Charts (n m : ℕ) where
  cs : Bool → Finset (Chart n m)
  deg : ∀ s c, c ∈ cs s → c.body.totalDegree ≤ T m+6
  cover : ∀ s θ x, ∃ c ∈ cs s, active c θ x
  exactAt' : ∀ s (q h y δ : ℝ) x, 0 < q → q < 1 → D (ofChart x) ≠ 0 → ∀ c ∈ cs s,
    active c (θ m q h y δ) x →
    base q h y δ s x = val c.body (θ m q h y δ) x ∧
    ∀ i, HasDerivAt (fun t => base q h y δ s (Patch.visit x i t))
      (aeval x (pderiv i (atθ (θ m q h y δ) c.body))) 0

def atlas (n m : ℕ) (hm : 0 < m) : Charts n m := by
  choose cs hd hv ht using fun s => valid_patch Q H Y E s n m hm
  refine ⟨cs,hd,hv,fun s q h y δ x hq hq' hx c hc ha => ?_⟩
  simpa only [exactAt,Qval,Hval,Yval,Eval] using
    ht s (θ m q h y δ) x (by simpa using hq) (by simpa using hq') hx c hc ha

abbrev Label (C : Charts n m) := Σ s : Bool, ↥(C.cs s)

def gather (C : Charts n m) : SignTree β Bool :=
  (SignTree.sequenceFinite fun l : Label C =>
    select l.1 l.2.val (C.deg l.1 l.2.val l.2.prop)).bind fun z => .leaf (decide (∃ l, z l = true))

theorem gather_spec (C : Charts n m) (hq : 0 < q) (hq' : q < 1) (hd : 0 < δ) :
    (gather C).run (atδ q h y δ) = true ↔ condition n m q h y δ := by
  rw [gather,SignTree.run_bind,SignTree.run_sequenceFinite,SignTree.run_leaf,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s,⟨c,hc⟩⟩,ht⟩
    obtain ⟨x,_,ha,hR,hD,hH⟩ := (select_spec s c (C.deg s c hc)).mp ht
    have hoc := (objective_continuous n m (sub_nonneg.mpr hq'.le) (sub_le_self _ hq.le)).comp ofC
    have hi := C.exactAt' s q h y δ x hq hq' (right_ne_zero_of_mul hD.ne') c hc ha
    apply (Witness.signedMax _ _ _ _ _ y (T m) ((RC q).comp ofC)
      (DC.comp ofC) hoc (JC.comp ofC) (fun z => (FC h z).comp ofC) (fun x => JN (ofChart x)) (ball hq) hd).mp
    refine ⟨s,x,hR.le,hD.le,?_⟩
    change 0 < score s q h y δ x
    rw [score_spec,hi.1]
    exact hH
  · rintro ⟨s,x,hR,hD,hH,hl⟩
    obtain ⟨c,hc,ha⟩ := C.cover s (θ m q h y δ) x
    obtain ⟨he,hp⟩ := C.exactAt' s q h y δ x hq hq' (right_ne_zero_of_mul hD.ne') c hc ha
    refine ⟨⟨s,c,hc⟩,(select_spec s c (C.deg s c hc)).mpr ⟨x,?_,ha,hR,hD,?_⟩⟩
    · apply Patch.stationary (base q h y δ s) x _ (a m) (pow_pos hd _) hp
      change IsLocalMax (score s q h y δ) x at hl
      simpa only [show score s q h y δ (n:=n) (m:=m) =
        fun z => base q h y δ s z - δ ^ b m * ∑ j, z j ^ (a m+1) from funext fun z => score_spec s z] using hl
    · change 0 < score s q h y δ x at hH
      rw [score_spec,he] at hH
      exact hH

def table (n m : ℕ) (hm : 0 < m) : Table := Germ.remove (gather (atlas n m hm))

theorem correct (hn : 0 < n) (hm : n ≤ m) :
    Correct n m (table n m (hn.trans_le hm)) := by
  intro q h y hq hq' hh
  rw [table,Germ.accept,strict_chart hn hm hq hq' hh]
  exact eventually_congr (eventually_mem_nhdsWithin.mono fun _ hd => gather_spec _ hq hq' hd)

theorem theorem3 (hn : 2 ≤ n) (hm : n < m) (hq : 0 < q) (hq' : q < 1) :
    let t := table n m (by omega)
    Correct n m t ∧
    (∀ c ∈ Icc (0:ℝ) 1, IsLeast (↑(losses t n m q c) : Set ℝ) (frontier m n (1-q) c)) ∧
    ∃ L h, IsLeast (↑(losses t n m q 1) : Set ℝ) L ∧ L = frontier m n (1-q) 1 ∧
      IsLeast (↑(squares t q L) : Set ℝ) h ∧ IsLeast (meeting m n (1-q)) (Real.sqrt h) :=
  ⟨correct (by omega) hm.le,ordered_rules (correct (by omega) hm.le) hm.le hq hq'⟩

#print axioms small
#print axioms equation_spec
#print axioms guards
#print axioms select_spec
#print axioms atlas
#print axioms gather_spec
#print axioms correct
#print axioms theorem3
end
end MAIS.O4.V2.Assembly
