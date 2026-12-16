import O4V2Graphs
import O4V2Arithmetic

/-! Executable sign constraints over a common primitive element. A zero
assertion must include a rational quotient identity, not a tiny interval.
Completeness is for arbitrary algebraic inputs and arbitrary finite trees. -/
open scoped Topology
open Filter Set Polynomial SignType
open MAIS.PolynomialBranches
namespace MAIS.O4.V2.Exact

inductive Gate (ι : Type) where
  | lit (b : Bool)
  | pos (p : T ι)
  | zero (p : T ι)
  | both (g h : Gate ι)
  | alt (g h : Gate ι)

namespace Gate
variable {ι κ : Type}

def sub (v : ι → T κ) : Gate ι → Gate κ
  | .lit b => .lit b
  | .pos p => .pos (p.sub v)
  | .zero p => .zero (p.sub v)
  | .both g h => .both (g.sub v) (h.sub v)
  | .alt g h => .alt (g.sub v) (h.sub v)

def Holds (x : ι → ℝ) : Gate ι → Prop
  | .lit b => b = true
  | .pos p => 0 < p.val x
  | .zero p => p.val x = 0
  | .both g h => g.Holds x ∧ h.Holds x
  | .alt g h => g.Holds x ∨ h.Holds x

theorem sub_spec (g : Gate ι) (v : ι → T κ) (x : κ → ℝ) :
    (g.sub v).Holds x ↔ g.Holds (fun i => (v i).val x) := by
  induction g <;> simp only [sub,Holds,T.sub_val, *]

theorem path (t : SignTree ι Bool) :
    ∃ g : Gate ι, ∀ x, g.Holds x ↔ t.run x = true := by
  induction t with
  | leaf b => exact ⟨.lit b,fun _ => Iff.rfl⟩
  | test p f ih =>
    choose g hg using ih
    obtain ⟨r,hr⟩ := T.from_mv p
    refine ⟨.alt (.both (.pos r) (g 1)) (.alt (.both (.zero r) (g 0))
      (.both (.pos (.mul (.lit (-1)) r)) (g (-1)))),fun x => ?_⟩
    simp only [Holds,T.val,Rat.cast_neg,Rat.cast_one,neg_one_mul,neg_pos,hr,hg,SignTree.run_test]
    rcases lt_trichotomy (MvPolynomial.aeval x p) 0 with h|h|h
    · simp only [h,h.ne,h.not_gt,sign_eq_neg_one_iff.mpr h,false_and,false_or,true_and]
    · simp [h]
    · simp only [h,h.ne',h.not_gt,sign_eq_one_iff.mpr h,false_and,or_false,true_and]

def check (P : U) (pool : List U) (l u : ℚ) : Gate Unit → Bool
  | .lit b => b
  | .pos p => p.positive l u
  | .zero p => pool.any fun w => p.equal (.mul P w)
  | .both g h => g.check P pool l u && h.check P pool l u
  | .alt g h => g.check P pool l u || h.check P pool l u

theorem sound (g : Gate Unit) {P : U} {pool : List U} {l u : ℚ} {t : ℝ}
    (hr : P.real t = 0) (ht : t ∈ Icc (l:ℝ) (u:ℝ)) (h : g.check P pool l u = true) :
    g.Holds (fun _ => t) := by
  induction g with
  | lit b => exact h
  | pos p => exact p.positive_sound h ht
  | zero p =>
    obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
    change p.real t = 0
    rw [T.real_spec,(T.equal_spec _ _).mp hw,T.poly,map_mul,← T.real_spec,hr,zero_mul]
  | both g f hg hf =>
    exact ⟨hg (Bool.and_eq_true_iff.mp h).1,hf (Bool.and_eq_true_iff.mp h).2⟩
  | alt g f hg hf => exact (Bool.or_eq_true_iff.mp h).imp hg hf

theorem complete (g : Gate Unit) {P : U} {t : ℝ}
    (hp : P.poly = minpoly ℚ t) (hg : g.Holds (fun _ => t)) :
    ∃ pool : List U, ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ∀ l u : ℚ, z = ((l:ℝ),(u:ℝ)) →
      ∀ ws : List U, pool ⊆ ws → g.check P ws l u = true := by
  induction g with
  | lit b => exact ⟨[],Eventually.of_forall fun _ _ _ _ _ _ => hg⟩
  | pos p =>
    refine ⟨[],(p.positive_complete (x:=t) hg).mono ?_⟩
    exact fun _ he l u e _ _ => he l u e
  | zero p =>
    change p.real t = 0 at hg
    rw [T.real_spec] at hg
    obtain ⟨q,hq⟩ := minpoly.dvd ℚ t hg
    obtain ⟨w,rfl⟩ := T.from_poly q
    refine ⟨[w],Eventually.of_forall fun _ l u _ ws hw => ?_⟩
    rw [check,List.any_eq_true]
    exact ⟨w,hw (List.mem_singleton.mpr rfl),(T.equal_spec _ _).mpr (by rw [T.poly,hp,hq])⟩
  | both g f ig if' =>
    obtain ⟨u,hu⟩ := ig hg.1
    obtain ⟨v,hv⟩ := if' hg.2
    refine ⟨u++v,?_⟩
    filter_upwards [hu,hv] with z hu hv
    intro a b e ws hw
    rw [check,Bool.and_eq_true_iff]
    exact ⟨hu a b e ws (fun _ h => hw (List.mem_append_left _ h)),
      hv a b e ws (fun _ h => hw (List.mem_append_right _ h))⟩
  | alt g f ig if' =>
    rcases hg with hg|hg
    · obtain ⟨u,hu⟩ := ig hg
      exact ⟨u,hu.mono fun _ h a b e ws hw => Bool.or_eq_true_iff.mpr (.inl (h a b e ws hw))⟩
    · obtain ⟨u,hu⟩ := if' hg
      exact ⟨u,hu.mono fun _ h a b e ws hw => Bool.or_eq_true_iff.mpr (.inr (h a b e ws hw))⟩
#print axioms path
#print axioms sound
#print axioms complete
end Gate
end MAIS.O4.V2.Exact
/-! Every finite algebraic tuple is a polynomial image of a single
real simple root. Rational brackets can be taken arbitrarily close. -/
open scoped Topology
open Filter Set Polynomial IntermediateField
namespace MAIS.O4.V2.Exact
section

theorem primitive {ι : Type} [Finite ι] (x : ι → ℝ) (hx : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ t : ℝ, IsAlgebraic ℚ t ∧ ∀ i, ∃ p : U, p.real t = x i := by
  let K := IntermediateField.adjoin ℚ (Set.range x)
  haveI : Finite (Set.range x) := Set.finite_range x
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩; exact (hx i).isIntegral)
  obtain ⟨u,hu⟩ := Field.exists_primitive_element ℚ K
  have hu' : Algebra.adjoin ℚ {u} = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element (IsIntegral.of_finite _ u) hu
  let e : K →ₐ[ℚ] ℝ := K.val
  refine ⟨e u,((IsIntegral.of_finite ℚ u).map e).isAlgebraic,fun i => ?_⟩
  let y : K := ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
  have hy : y ∈ Algebra.adjoin ℚ {u} := by rw [hu']; trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨P,hP⟩ := hy
  obtain ⟨p,rfl⟩ := T.from_poly P
  change aeval u p.poly = y at hP
  exact ⟨p,by rw [T.real_spec,Polynomial.aeval_algHom_apply,hP]; rfl⟩

theorem around {t : ℝ} {s : Set (ℝ × ℝ)} (hs : s ∈ 𝓝 (t,t)) :
    ∃ l u : ℚ, (l:ℝ) < t ∧ t < (u:ℝ) ∧ ((l:ℝ),(u:ℝ)) ∈ s := by
  obtain ⟨a,ha,b,hb,hh⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨η,hη,hf⟩ := Metric.mem_nhds_iff.mp hb
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (sub_lt_self t hε)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (lt_add_of_pos_right t hη)
  exact ⟨l,u,hl',hu,hh ⟨he (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith),
    hf (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith)⟩⟩

theorem cross {t : ℝ} (ht : IsAlgebraic ℚ t) {P : U} (hp : P.poly = minpoly ℚ t) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), z.1 < t → t < z.2 → P.real z.1 * P.real z.2 < 0 := by
  let f := P.poly.map (algebraMap ℚ ℝ)
  have he (x : ℝ) : P.real x = f.eval x := by rw [T.real_spec,← eval_map_algebraMap]
  have hz : f.IsRoot t := by rw [IsRoot.def,← he,T.real_spec,hp,minpoly.aeval]
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hz
  have hn : g.eval t ≠ 0 := by
    have hd : (derivative f).eval t ≠ 0 := by
      unfold f; rw [derivative_map,eval_map_algebraMap,hp]
      exact (minpoly.irreducible ht.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _)
    rwa [hg,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at hd
  have hc : Continuous (fun z : ℝ × ℝ => g.eval z.1 * g.eval z.2) :=
    (g.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  have hh : 0 < g.eval t * g.eval t := mul_self_pos.mpr hn
  filter_upwards [hc.continuousAt (x:=(t,t)) |>.eventually (lt_mem_nhds hh)] with z h
  intro hl hu
  rw [he,he,hg,eval_mul,eval_mul,eval_sub,eval_sub,eval_X,eval_X,eval_C,eval_C,mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hl) (sub_pos.mpr hu)) h

def bracket (P : U) (l u : ℚ) := decide (l < u ∧ P.rat l * P.rat u < 0)

theorem bracket_spec (P : U) (l u : ℚ) :
    bracket P l u = true ↔ (l:ℝ) < (u:ℝ) ∧ P.real l * P.real u < 0 := by
  rw [bracket,decide_eq_true_eq,← T.rat_real,← T.rat_real,← Rat.cast_mul]
  norm_cast

theorem root {P : U} {l u : ℚ} (h : bracket P l u = true) :
    ∃ x ∈ Icc (l:ℝ) (u:ℝ), P.real x = 0 := by
  obtain ⟨hl,hh⟩ := (bracket_spec _ _ _).mp h
  rcases mul_neg_iff.mp hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact intermediate_value_Icc' hl.le P.cont.continuousOn ⟨h₂.le,h₁.le⟩
  · exact intermediate_value_Icc hl.le P.cont.continuousOn ⟨h₁.le,h₂.le⟩

#print axioms primitive
#print axioms around
#print axioms cross
#print axioms root
end
end MAIS.O4.V2.Exact

/-! Executable rational-only search. Fixed dimensions determine a finite
pair of gates once and for all. Arbitrary-degree algebraic inputs are
presented by a rational polynomial plus an isolating rational interval.
A result is a polynomial image of ANY root of a rational polynomial in
a certified sign-changing interval. All such roots give the same value.
No approximate tests, external root solver or axiom for computability. -/
open scoped Topology
open Filter Set Polynomial
open MAIS.PolynomialBranches
namespace MAIS.O4.V2.Exact

structure Name where
  p : U
  l : ℚ
  u : ℚ

def Name.rep (N : Name) (x : ℝ) := ∀ z : ℝ,
  (N.p.real z = 0 ∧ (N.l : ℝ) < z ∧ z < (N.u : ℝ)) ↔ z = x

theorem named {x : ℝ} (hx : IsAlgebraic ℚ x) : ∃ N : Name, N.rep x := by
  obtain ⟨p,hp⟩ := T.from_poly (minpoly ℚ x)
  have hfin := (p.poly.rootSet_finite ℝ).diff (t:={x})
  have hm : x ∈ (p.poly.rootSet ℝ \ {x})ᶜ := fun h => h.2 rfl
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hfin.isClosed.isOpen_compl.mem_nhds hm)
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (sub_lt_self x hε)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
  refine ⟨⟨p,l,u⟩,fun z => ?_⟩
  change (p.real z = 0 ∧ (l:ℝ) < z ∧ z < (u:ℝ)) ↔ _
  rw [T.real_spec]
  constructor
  · rintro ⟨hz,h₁,h₂⟩
    by_contra hne
    have hi : z ∈ Metric.ball x ε := by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
    exact he hi ⟨mem_rootSet.mpr ⟨hp.trans_ne (minpoly.ne_zero hx.isIntegral),hz⟩,hne⟩
  · rintro rfl
    exact ⟨by rw [hp,minpoly.aeval],hl',hu⟩

def Name.test (N : Name) (i : Inputs) : Gate Inputs :=
  .both (.zero (N.p.sub fun _ => .var i))
    (.both (.pos (.add (.var i) (.lit (-N.l)))) (.pos (.add (.lit N.u) (.mul (.lit (-1)) (.var i)))))

theorem Name.test_iff {N : Name} {v : ℝ} (hn : N.rep v) (i : Inputs) (x : Inputs → ℝ) :
    (N.test i).Holds x ↔ x i = v := by
  rw [← hn]
  simp only [test,Gate.Holds,T.sub_val,T.val,T.real,Rat.cast_neg,Rat.cast_one,neg_one_mul,
    ← sub_eq_add_neg,sub_pos]

structure Cert where
  P : U
  l : ℚ
  u : ℚ
  q : U
  c : U
  z : U
  pool : List U
deriving Encodable

def Cert.v (w : Cert) : Inputs → U
  | some false => w.q
  | some true => w.c
  | none => w.z

def Cert.denotes (w : Cert) (z : ℝ) : Prop :=
  (∃ t ∈ Icc (w.l:ℝ) (w.u:ℝ), w.P.real t = 0) ∧
  ∀ t ∈ Icc (w.l:ℝ) (w.u:ℝ), w.P.real t = 0 → w.z.real t = z

def Cert.check (g : Gate Inputs) (w : Cert) : Bool :=
  bracket w.P w.l w.u && (g.sub w.v).check w.P w.pool w.l w.u

theorem Cert.sound (g : Gate Inputs) {z : ℝ} (hg : ∀ x, g.Holds x → x none = z)
    (w : Cert) (hw : w.check g = true) : w.denotes z := by
  obtain ⟨hb,hv⟩ := Bool.and_eq_true_iff.mp hw
  exact ⟨root hb,fun t ht hr => hg _ ((Gate.sub_spec _ _ _).mp
    (Gate.sound _ hr ht hv))⟩

theorem Cert.complete (g : Gate Inputs) (x : Inputs → ℝ)
    (hx : ∀ i, IsAlgebraic ℚ (x i)) (hg : g.Holds x) : ∃ w : Cert, w.check g = true := by
  obtain ⟨t,ht,hz⟩ := primitive x hx
  choose v hv using hz
  obtain ⟨P,hP⟩ := T.from_poly (minpoly ℚ t)
  have hg' : (g.sub v).Holds (fun _ => t) := (Gate.sub_spec _ _ _).mpr
    (show g.Holds (fun i => (v i).real t) from by simpa only [hv] using hg)
  obtain ⟨ws,hw⟩ := Gate.complete _ hP hg'
  obtain ⟨l,u,hl,hu,hc⟩ := around (hw.and (cross ht hP))
  let w : Cert := ⟨P,l,u,v (some false),v (some true),v none,ws⟩
  have he : w.v = v := by
    funext i; rcases i with _|(_|_) <;> rfl
  refine ⟨w,?_⟩
  rw [check,he,Bool.and_eq_true_iff]
  exact ⟨(bracket_spec P l u).mpr ⟨hl.trans hu,hc.2 hl hu⟩,hc.1 l u rfl ws (fun _ h => h)⟩

def attempt (g : Gate Inputs) (k : ℕ) : Option Cert :=
  (Encodable.decode k).filter (Cert.check g)

def search (g : Gate Inputs) : ℕ → Option Cert
  | 0 => none
  | k+1 => (search g k).or (attempt g k)

theorem verified (g : Gate Inputs) {w : Cert} {k : ℕ} (h : search g k = some w) :
    w.check g = true := by
  induction k with
  | zero => simp [search] at h
  | succ k ih =>
    rw [search] at h
    cases he : search g k with
    | some v => exact ih (by simpa [he] using h)
    | none =>
      have ht : attempt g k = some w := by simpa [he] using h
      rw [attempt,Option.filter_eq_some_iff] at ht
      exact ht.2

theorem terminates (g : Gate Inputs) (hc : ∃ w : Cert, w.check g = true) :
    ∃ N : ℕ, ∀ k ≥ N, ∃ w, search g k = some w := by
  obtain ⟨w,hw⟩ := hc
  let n := Encodable.encode w
  have he : attempt g n = some w := Option.filter_eq_some_iff.mpr ⟨Encodable.encodek w,hw⟩
  refine ⟨n+1,fun k hk => ?_⟩
  induction k, hk using Nat.le_induction with
  | base =>
    rw [search,he]
    cases search g n with
    | none => exact ⟨w,rfl⟩
    | some v => exact ⟨v,rfl⟩
  | succ k _ ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨v,by rw [search,hv]; rfl⟩

def query (g : Gate Inputs) (Q C : Name) : Gate Inputs :=
  .both (Q.test (some false)) (.both (C.test (some true)) g)

def run (g : Gate Inputs) (Q C : Name) (k : ℕ) := search (query g Q C) k

def Computes (g : Gate Inputs) (Q C : Name) (z : ℝ) : Prop :=
  (∃ N : ℕ, ∀ k ≥ N, ∃ w, run g Q C k = some w) ∧
  (∀ k w, run g Q C k = some w → w.denotes z)

theorem machine {g : Gate Inputs} {t : Table} (hg : ∀ x, g.Holds x ↔ t.run x = true)
    {q c z : ℝ} {Q C : Name} (hQ : Q.rep q) (hC : C.rep c)
    (hq : IsAlgebraic ℚ q) (hc : IsAlgebraic ℚ c)
    (ht : ∀ y, t.run (input q c y) = true ↔ y = z) : Computes g Q C z := by
  constructor
  · apply terminates
    apply Cert.complete _ (input q c z)
    · rintro (_|(_|_))
      · exact Graph.algebraic hq hc ht
      · exact hq
      · exact hc
    · exact ⟨(Name.test_iff hQ _ _).mpr rfl,(Name.test_iff hC _ _).mpr rfl,(hg _).mpr ((ht _).mpr rfl)⟩
  · intro k w hw
    refine w.sound (query g Q C) ?_ (verified _ hw)
    rintro x ⟨h₁,h₂,h₃⟩
    have he : x = input q c (x none) := by
      funext i
      rcases i with _|(_|_)
      · rfl
      · exact (Name.test_iff hQ _ _).mp h₁
      · exact (Name.test_iff hC _ _).mp h₂
    exact (ht _).mp (he ▸ (hg x).mp h₃)

open O4FirstCap Rank
theorem effective {n m : ℕ} (hn : 2 ≤ n) (hm : n < m) :
    ∃ g₁ g₂ : Gate Inputs, ∀ (q c : ℝ) (Q C : Name),
      Q.rep q → C.rep c → IsAlgebraic ℚ q → IsAlgebraic ℚ c → 0 < q → q < 1 → c ∈ Icc (0:ℝ) 1 →
      Computes g₁ Q C (frontier m n (1-q) c) ∧
      ∃ z, IsLeast (meeting m n (1-q)) z ∧ Computes g₂ Q C z := by
  let t := Assembly.table n m (by omega)
  have ht : Correct n m t := Assembly.correct (by omega) hm.le
  obtain ⟨g₁,h₁⟩ := Gate.path (Graph.loss t)
  obtain ⟨g₂,h₂⟩ := Gate.path (Graph.cap t)
  refine ⟨g₁,g₂,fun q c Q C hQ hC hq hc hq₀ hq₁ hc₀ => ?_⟩
  obtain ⟨z,hz⟩ := critical_exists hm.le (sub_nonneg.mpr hq₁.le) (sub_lt_self _ hq₀)
  refine ⟨machine h₁ hQ hC hq hc (fun _ => Graph.loss_iff ht hq₀ hq₁ hc₀),
    z,hz,machine h₂ hQ hC hq hc ?_⟩
  intro y
  rw [Graph.cap_iff ht hm.le hq₀ hq₁]
  exact ⟨fun h => h.unique hz,fun e => by rw [e]; exact hz⟩

#print axioms named
#print axioms Cert.sound
#print axioms Cert.complete
#print axioms verified
#print axioms terminates
#print axioms machine
#print axioms effective
end MAIS.O4.V2.Exact

namespace MAIS.O4.V2.Exact.Replay
/-! Small execution tests. The proofs above, not these tests, establish
correctness. An exact irrational zero requires the quotient, and an
interval straddling that zero cannot certify a strict positive sign. -/
def p : U := .add (.mul (.var ()) (.var ())) (.lit (-2))
def n : Name := ⟨p,1,2⟩
#eval bracket p 1 2
#eval (Gate.zero p).check p [.lit 1] 1 2
#eval (Gate.zero p).check p [.lit 0] 1 2
#eval (Gate.pos p).check p [] 1 2
#eval (run (.lit true) n n 2).isSome
end MAIS.O4.V2.Exact.Replay
