import MixedTest
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Four real inputs with an identical radial loss

The map 'channels' is the actual vector of residuals, with zeros added at unused
positions. A fixed sign code chooses a polynomial circuit on each coefficient
algebra. 'radial_separation' is the combined statement. The proof for the
positive type is a separate argument in D3 and D4, with no Milner bound imported.
-/

open TrivSqZeroExt
namespace Radial
set_option autoImplicit false
noncomputable section

abbrev W := Fin 4 → ℝ
/-- A second copy carrying a square-zero indeterminate. -/
def Pair (R : Type) := TrivSqZeroExt R R

namespace Pair
variable {R : Type} [CommRing R]

instance : CommRing (Pair R) := inferInstanceAs (CommRing (TrivSqZeroExt R R))
instance [Algebra ℝ R] : Algebra ℝ (Pair R) := inferInstanceAs (Algebra ℝ (TrivSqZeroExt R R))
instance [Algebra ℝ R] [Module.Finite ℝ R] : Module.Finite ℝ (Pair R) :=
  inferInstanceAs (Module.Finite ℝ (R × R))

def c (u : Pair R) := (show TrivSqZeroExt R R from u).fst
def b (u : Pair R) := (show TrivSqZeroExt R R from u).snd
def of (x y : R) : Pair R := show R × R from (x,y)

omit [CommRing R] in
@[simp] lemma c_of (x y : R) : c (of x y) = x := rfl
omit [CommRing R] in
@[simp] lemma b_of (x y : R) : b (of x y) = y := rfl
@[simp] lemma c_mul (x y : Pair R) : c (x*y) = c x * c y := rfl
@[simp] lemma b_mul (x y : Pair R) : b (x*y) = c x * b y + b x * c y := rfl
@[simp] lemma c_add (x y : Pair R) : c (x+y) = c x + c y := rfl
@[simp] lemma b_add (x y : Pair R) : b (x+y) = b x + b y := rfl
@[simp] lemma c_zero : c (0 : Pair R) = (0 : R) := rfl
@[simp] lemma b_zero : b (0 : Pair R) = (0 : R) := rfl
@[simp] lemma c_one : c (1 : Pair R) = (1 : R) := rfl
@[simp] lemma b_one : b (1 : Pair R) = (0 : R) := rfl
@[simp] lemma c_neg (x : Pair R) : c (-x) = -c x := rfl
@[simp] lemma b_neg (x : Pair R) : b (-x) = -b x := rfl
@[simp] lemma c_smul [Algebra ℝ R] (a : ℝ) (x : Pair R) : c (a • x) = a • c x := rfl
@[simp] lemma b_smul [Algebra ℝ R] (a : ℝ) (x : Pair R) : b (a • x) = a • b x := rfl

lemma unit_iff (x : Pair R) : IsUnit x ↔ IsUnit (c x) :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst (x := (show TrivSqZeroExt R R from x))

omit [CommRing R] in
lemma ext_iff (x y : Pair R) : x = y ↔ c x = c y ∧ b x = b y :=
  TrivSqZeroExt.ext_iff (x := (show TrivSqZeroExt R R from x))
    (y := (show TrivSqZeroExt R R from y))

def lc [Algebra ℝ R] : Pair R →ₗ[ℝ] R where
  toFun := c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def lb [Algebra ℝ R] : Pair R →ₗ[ℝ] R where
  toFun := b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dim [Algebra ℝ R] [Module.Finite ℝ R] :
    Module.finrank ℝ (Pair R) = 2 * Module.finrank ℝ R := by
  change Module.finrank ℝ (R × R) = _
  rw [Module.finrank_prod, two_mul]

end Pair

open Pair
abbrev D1 := Pair ℝ
abbrev D2 := Pair D1
abbrev D3 := Pair D2
abbrev D4 := Pair D3

def residue (a : D3) : ℝ := c (c (c a))
def res : D3 →ₗ[ℝ] ℝ := lc.comp (lc.comp lc)
lemma unit_res (a : D3) (h : residue a ≠ 0) : IsUnit a := by
  rw [unit_iff, unit_iff, unit_iff, isUnit_iff_ne_zero]
  exact h

/-- Pair the three complementary, nonconstant pairs of coordinates of D3. -/
def obs : D3 →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun a :=
    (b (c (c a)) + c (b (b a)),
     c (b (c a)) + b (c (b a)),
     c (c (b a)) + b (b (c a)))
  map_add' := by
    intro x y
    apply Prod.ext
    · simp only [c_add, b_add, Prod.fst_add]; ring
    · apply Prod.ext <;> simp only [c_add, b_add, Prod.snd_add, Prod.fst_add] <;> ring
  map_smul' := by
    intro s a
    apply Prod.ext
    · simp only [b_smul,c_smul,Prod.smul_fst,RingHom.id_apply,smul_add]
    · apply Prod.ext <;> simp only [b_smul,c_smul,Prod.smul_snd,Prod.smul_fst,RingHom.id_apply,smul_add]

lemma zero_obs (a : D3) (hs : a*a = 0) (ho : obs a = 0) :
    ∀ d : D3, a*d = residue d • a := by
  have h0 := congrArg (fun z : D3 => c (c (c z))) hs
  have hz := congrArg (fun z : D3 => b (b (b z))) hs
  simp only [b_mul,c_mul,b_add,b_zero,c_zero] at h0 hz
  have h000 : c (c (c a)) = 0 := by simpa only [← pow_two, sq_eq_zero_iff] using h0
  have h1 : b (c (c a)) + c (b (b a)) = 0 := congrArg Prod.fst ho
  have h2 : c (b (c a)) + b (c (b a)) = 0 := congrArg (fun p => p.2.1) ho
  have h3 : c (c (b a)) + b (b (c a)) = 0 := congrArg (fun p => p.2.2) ho
  have hx : c (b (b a)) = -b (c (c a)) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h1)
  have hy : b (c (b a)) = -c (b (c a)) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h2)
  have hw : b (b (c a)) = -c (c (b a)) := eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h3)
  rw [h000,hx,hy,hw] at hz
  have z1 : b (c (c a)) = 0 := by nlinarith [sq_nonneg (c (b (c a))), sq_nonneg (c (c (b a)))]
  have z2 : c (b (c a)) = 0 := by nlinarith [sq_nonneg (b (c (c a))), sq_nonneg (c (c (b a)))]
  have z3 : c (c (b a)) = 0 := by nlinarith [sq_nonneg (b (c (c a))), sq_nonneg (c (b (c a)))]
  intro d
  simp [Pair.ext_iff, residue, hx, hy, hw, h000, z1,z2,z3, mul_comm]

theorem dimension_four : Module.finrank ℝ D4 = 16 := by
  simp only [D4, D3, D2, D1, dim, Module.finrank_self]

def dot (x y : W) : ℝ := ∑ i, x i * y i

def against (x : W) : W →ₗ[ℝ] ℝ where
  toFun := dot x
  map_add' := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

lemma dot_ne {x : W} (h : x ≠ 0) : dot x x ≠ 0 := by
  intro hz
  apply h
  funext i
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)).mp hz i (Finset.mem_univ _)
  change x i = (0 : ℝ)
  simpa only [← pow_two, sq_eq_zero_iff] using hj

lemma has_kernel {B : Type} [AddCommGroup B] [Module ℝ B] [Module.Finite ℝ B]
    (f : W →ₗ[ℝ] B) (small : Module.finrank ℝ B < 4) :
    ∃ x, x ≠ 0 ∧ f x = 0 := by
  have hne : f.ker ≠ ⊥ := by
    intro trivial
    have hh := LinearMap.finrank_le_finrank_of_injective
      (LinearMap.ker_eq_bot.mp trivial)
    rw [Module.finrank_pi, Fintype.card_fin] at hh
    exact (Nat.not_lt_of_ge hh) small
  obtain ⟨x, hx, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, nz, LinearMap.mem_ker.mp hx⟩

lemma projected_inj {B : Type} [CommRing B] [Algebra ℝ B]
    (f : W →ₗ[ℝ] Pair B) (s : Pair B)
    (hs : s ≠ 0) (have_sq : ∀ x, f x * f x = dot x x • s) :
    Function.Injective ⇑((lc (R := B)).comp f) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  change c (f x) = 0 at hx
  by_contra hn
  have zero : f x * f x = 0 := by simp [Pair.ext_iff, hx]
  rw [have_sq] at zero
  exact hs ((smul_eq_zero.mp zero).resolve_left (dot_ne hn))

lemma d3_impossible (f : W →ₗ[ℝ] D3) (s : D3)
    (nil : s*s = 0) (have_sq : ∀ x, f x * f x = dot x x • s) : s = 0 := by
  by_contra nz
  have inj := projected_inj f s nz have_sq
  have eq : Module.finrank ℝ W = Module.finrank ℝ D2 := by
    simp only [D2,D1,dim,Module.finrank_self,W,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj 1
  change c (f x) = 1 at hx
  have hh : f x * f x * (f x * f x) = 0 := by
    rw [have_sq, smul_mul_assoc, mul_smul_comm, nil, smul_zero, smul_zero]
  have ht := congrArg (fun z : D3 => c (c (c z))) hh
  simp [hx] at ht

/-- A positive definite four-dimensional multiplication pairing cannot
survive in the real four-direction table. -/
theorem definite_vanishes (f : W →ₗ[ℝ] D4) (s : D4) (nil : s*s = 0)
    (pair : ∀ x y, f x * f y = dot x y • s) : s = 0 := by
  let A := (lc (R := D3)).comp f
  let B := (lb (R := D3)).comp f
  have ha : c s = 0 := by
    refine d3_impossible A (c s) ?_ (fun x => ?_)
    · simpa only [c_mul, c_zero] using congrArg c nil
    · change c (f x) * c (f x) = dot x x • c s
      simpa only [c_mul, c_smul] using congrArg c (pair x x)
  by_contra nz
  have inj : Function.Injective A := projected_inj f s nz (fun x => pair x x)
  obtain ⟨x, nx, ox⟩ := has_kernel (obs.comp A) (by
    simp only [Module.finrank_prod, Module.finrank_self]
    decide)
  have zxx : A x * A x = 0 := by
    change c (f x) * c (f x) = 0
    simpa only [c_mul, c_smul, ha, smul_zero] using congrArg c (pair x x)
  have top := zero_obs (A x) zxx ox
  have one : IsUnit (B x) := by
    apply unit_res
    intro h0
    have z : A x * B x = 0 := (top _).trans (by rw [h0, zero_smul])
    have hz : f x * f x = 0 := by
      rw [Pair.ext_iff, c_mul, b_mul, c_zero, b_zero]
      refine ⟨zxx, ?_⟩
      change A x * B x + B x * A x = 0
      rw [mul_comm (B x), z, zero_add]
    rw [pair] at hz
    exact nz ((smul_eq_zero.mp hz).resolve_left (dot_ne nx))
  obtain ⟨y, ny, hy⟩ := has_kernel ((res.comp B).prod (against x)) (by
    simp only [Module.finrank_prod, Module.finrank_self]
    decide)
  have hby : residue (B y) = 0 := congrArg Prod.fst hy
  have hxy : dot x y = 0 := congrArg Prod.snd hy
  have hprod : f x * f y = 0 := by rw [pair, hxy, zero_smul]
  have z := congrArg b hprod
  rw [b_mul, b_zero] at z
  change A x * B y + B x * A y = 0 at z
  rw [top, hby, zero_smul, zero_add] at z
  have az : A y = 0 := one.mul_right_eq_zero.mp z
  exact ny (inj (az.trans (map_zero A).symm))

/-- 'none' means the fully constrained comparator.
    'some ε' encodes a real diagonal form with signs in {+1,-1}. -/
abbrev Model := Option (Fin 4 → Bool)

def sg (t : Bool) : ℝ := if t then (1 : ℝ) else -1

def pos : Fin 4 → Bool := fun _ => true
def splitSigns : Fin 4 → Bool := fun i => decide (i.val < 2)

def weight (e f : Bool) := Real.sqrt (2 * (3 + sg e * sg f))

lemma weight_sq (e f : Bool) : weight e f ^ 2 = 2 * (3 + sg e * sg f) := by
  apply Real.sq_sqrt
  cases e <;> cases f <;> norm_num [sg]

lemma weight_ne (e f : Bool) : weight e f ≠ 0 := by
  intro h
  have hq := weight_sq e f
  rw [h] at hq
  cases e <;> cases f <;> norm_num [sg] at hq

variable {A : Type} [CommRing A]

def radial (x : Fin 4 → A) := ∑ i, (x i)^2

def common (x : Fin 4 → A) : Fin 4 → A := fun i => radial x * x i

def triple [Algebra ℝ A] (m : Model) (i j : Fin 4) (x y : A) : A × A × A :=
  match m with
  | none => (x^2, y^2, Real.sqrt 6 • (x*y))
  | some ε => (sg (ε i) • x^2 - sg (ε j) • y^2, 0, weight (ε i) (ε j) • (x*y))

def channels [Algebra ℝ A] (m : Model) (x : Fin 4 → A) :
    (Fin 4 → A) × (Fin 4 → Fin 4 → A × A × A) :=
  (common x, fun i j => if i < j then triple m i j (x i) (x j) else 0)

def score (u : ℝ × ℝ × ℝ) := u.1^2 + u.2.1^2 + u.2.2^2

def loss (m : Model) (x : W) :=
  (∑ i, ((channels m x).1 i)^2) + ∑ i, ∑ j, score ((channels m x).2 i j)

lemma triple_score (m : Model) (i j : Fin 4) (x y : ℝ) :
    score (triple m i j x y) = x^4 + y^4 + 6*(x*y)^2 := by
  cases m with
  | none =>
    simp only [triple, score,smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
    ring
  | some ε =>
    simp only [triple, score, smul_eq_mul]
    rw [mul_pow (weight _ _), weight_sq]
    cases h : ε i <;> cases h' : ε j <;> simp only [sg, Bool.false_eq_true, ite_true, ite_false] <;> ring

lemma single_score (m : Model) (x : W) (i j : Fin 4) :
    score ((channels m x).2 i j) =
      if i < j then x i ^ 4 + x j ^ 4 + 6 * (x i * x j)^2 else 0 := by
  by_cases h : i < j
  · simp only [channels, ite_eq_left h, triple_score]
  · simp [channels, h, score]

theorem radial_loss (m : Model) (x : W) :
    loss m x = 3 * radial x ^ 2 + radial x ^ 3 := by
  unfold loss
  simp only [single_score]
  change (∑ i, (common x i)^2) + _ = _
  simp only [common, radial, Fin.sum_univ_four]
  norm_num [Fin.lt_def]
  ring

lemma common_eq_zero {x : W} (h : radial x = 0) : x = 0 := by
  by_contra hn
  apply dot_ne hn
  simpa only [radial, dot, pow_two] using h

theorem channels_injective (m : Model) : Function.Injective (channels (A := ℝ) m) := by
  intro x y h
  have hc : common x = common y := congrArg Prod.fst h
  have pow3 (z : W) : radial (common z) = radial z ^ 3 := by
    unfold radial common
    simp only [mul_pow, ← Finset.mul_sum]
    change radial z ^ 2 * radial z = _
    exact (pow_succ _ 2).symm
  have he : radial x = radial y := by
    apply Odd.pow_injective (show Odd 3 by decide)
    change radial x ^ 3 = radial y ^ 3
    rw [← pow3, ← pow3, hc]
  by_cases hx : radial x = 0
  · exact (common_eq_zero hx).trans (common_eq_zero (he.symm.trans hx)).symm
  funext i
  apply mul_left_cancel₀ hx
  have hv := congrFun hc i
  simpa only [common, ← he] using hv

def ZeroProfile [Algebra ℝ A] (ε : Fin 4 → Bool) (x : Fin 4 → A) : Prop :=
  (∀ i j, i ≠ j → x i * x j = 0) ∧
  (∀ i j, sg (ε i) • x i ^ 2 = sg (ε j) • x j ^ 2)

lemma get_zero [Algebra ℝ A] {m : Model} {x : Fin 4 → A}
    (h : channels m x = 0) {i j : Fin 4} (hij : i < j) :
    triple m i j (x i) (x j) = 0 := by
  have h0 := congrArg (fun z => z.2 i j) h
  change (if i < j then triple m i j (x i) (x j) else 0) = 0 at h0
  rwa [ite_eq_left hij] at h0

lemma zero_profile [Algebra ℝ A] {ε : Fin 4 → Bool} {x : Fin 4 → A}
    (h : channels (some ε) x = 0) : ZeroProfile ε x := by
  have pair {i j} (hij : i < j) :
      x i * x j = 0 ∧ sg (ε i) • x i ^ 2 = sg (ε j) • x j ^ 2 := by
    have h0 := get_zero h hij
    have h2 : weight (ε i) (ε j) • (x i * x j) = 0 := congrArg (fun z => z.2.2) h0
    exact ⟨(smul_eq_zero.mp h2).resolve_left (weight_ne _ _),
      sub_eq_zero.mp (congrArg Prod.fst h0)⟩
  constructor
  · intro i j ne
    rcases lt_or_gt_of_ne ne with hj | hj
    · exact (pair hj).1
    · rw [mul_comm]
      exact (pair hj).1
  · intro i j
    rcases lt_trichotomy i j with hj | rfl | hj
    · exact (pair hj).2
    · rfl
    · exact (pair hj).2.symm

lemma all_zero [Algebra ℝ A] (m : Model) {x : Fin 4 → A}
    (hz : ∀ i j, x i * x j = 0) : channels m x = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
  · change radial x * x i = 0
    simp [radial, pow_two, hz]
  · change (if i < j then triple m i j (x i) (x j) else 0) = 0
    cases m <;> simp [triple, pow_two, hz]

lemma comparator_sq [Algebra ℝ A] {x : Fin 4 → A}
    (h : channels none x = 0) (i : Fin 4) : x i ^ 2 = 0 := by
  by_cases hi : i = 0
  · subst i
    exact congrArg Prod.fst (get_zero h (show (0 : Fin 4) < 1 by decide))
  · have hj : (0 : Fin 4) < i := Fin.pos_iff_ne_zero.mpr hi
    exact congrArg (fun z => z.2.1) (get_zero h hj)

lemma comparator_zero [Algebra ℝ A] {x : Fin 4 → A}
    (h : channels none x = 0) (i j : Fin 4) : x i * x j = 0 := by
  have aux {a b} (hlt : a < b) : x a * x b = 0 := by
    have he : Real.sqrt 6 • (x a * x b) = 0 := congrArg (fun z => z.2.2) (get_zero h hlt)
    exact (smul_eq_zero.mp he).resolve_left (by positivity)
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact aux lt
  · rw [← pow_two, comparator_sq h]
  · rw [mul_comm]; exact aux gt

def lin [Algebra ℝ A] (u : Fin 4 → A) : W →ₗ[ℝ] A where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' s x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

lemma lin_mul [Algebra ℝ A] {u : Fin 4 → A} {s : A}
    (sq : ∀ i, u i ^ 2 = s) (orth : ∀ i j, i ≠ j → u i * u j = 0) (x y : W) :
    lin u x * lin u y = dot x y • s := by
  change (∑ i, x i • u i) * (∑ i, y i • u i) = _
  rw [Finset.sum_mul_sum]
  unfold dot
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [smul_mul_assoc, mul_smul_comm, ← pow_two, sq, smul_smul]
  · intro j _ hne
    rw [smul_mul_assoc, mul_smul_comm, orth i j (Ne.symm hne), smul_zero, smul_zero]

theorem definite_vs_comparator (x : Fin 4 → D4) :
    channels (some pos) x = 0 ↔ channels none x = 0 := by
  constructor
  · intro h
    obtain ⟨orth, same⟩ := zero_profile h
    let s := (x 0)^2
    have sq : ∀ i, x i ^ 2 = s := by
      intro i
      simpa only [pos, sg, ite_true, one_smul, s] using same i 0
    have nil : s*s = 0 := by
      nth_rw 1 [← sq 0]
      nth_rw 1 [← sq 1]
      rw [← mul_pow, orth 0 1 (by decide), zero_pow (by decide : 2 ≠ 0)]
    have killed := definite_vanishes (lin x) s nil (lin_mul sq orth)
    apply all_zero
    intro i j
    by_cases eq : i=j
    · subst j
      rw [← pow_two, sq, killed]
    exact orth i j eq
  · intro h
    exact all_zero _ (comparator_zero h)

/-- Two complementary pairs of squarefree monomials in the four-direction table. -/
def e : D1 := Pair.of 0 1
def u : D3 := Pair.of (Pair.of 0 e) 0
def v : D3 := Pair.of 0 (Pair.of e 0)
def u' : D3 := Pair.of 0 1
def v' : D3 := Pair.of (Pair.of 0 1) 0

def witness : Fin 4 → D4 :=
  ![Pair.of u u', Pair.of v v', Pair.of u (-u'), Pair.of v (-v')]

def top : D4 := Pair.of 0 (Pair.of 0 (Pair.of 0 (Pair.of 0 2)))

lemma witness_square (i : Fin 4) : witness i ^ 2 = sg (splitSigns i) • top := by
  fin_cases i <;>
    norm_num [Pair.ext_iff, witness, splitSigns, sg, u, v, u', v', e, top, pow_two]

lemma witness_orth (i j : Fin 4) (h : i < j) : witness i * witness j = 0 := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | norm_num [Pair.ext_iff, witness, u, v, u', v', e]

theorem split_detected : channels (some splitSigns) witness = 0 ∧ channels none witness ≠ 0 := by
  constructor
  · have hrad : radial witness = 0 := by
      simp only [radial, Fin.sum_univ_four, witness_square]
      norm_num [sg, splitSigns]
    refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => ?_)
    · change radial witness * witness i = 0
      rw [hrad, zero_mul]
    · change (if i < j then triple (some splitSigns) i j (witness i) (witness j) else 0) = 0
      split
      · next h =>
          have sh (q : Fin 4) : sg (splitSigns q) * sg (splitSigns q) = 1 := by
            cases hq : splitSigns q <;> norm_num [sg]
          simp only [triple, witness_square, witness_orth i j h, smul_smul, sh,
            sub_self, smul_zero]
          rfl
      · rfl
  · intro h
    have hsq := comparator_sq h 0
    rw [witness_square] at hsq
    have hn : top ≠ 0 := by norm_num [Pair.ext_iff, top]
    exact hn (by simpa [sg, splitSigns] using hsq)
open MvPowerSeries

/-- A vanishing product in a weighted-order quotient kills one of the squares. -/
lemma cut_dichotomy {σ : Type} (w : σ → ℕ) (N : ℕ)
    (x y : MvPowerSeries σ ℝ ⧸ MixedTest.cut ℝ w N) (he : x*y = 0) :
    x^2 = 0 ∨ y^2 = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at he
  change (N : ℕ∞) ≤ weightedOrder w (f*g) at he
  rw [weightedOrder_mul] at he
  rcases le_total (weightedOrder w f) (weightedOrder w g) with h | h
  · right
    rw [pow_two, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    change (N : ℕ∞) ≤ weightedOrder w (g*g)
    rw [weightedOrder_mul]
    exact he.trans (add_le_add_left h _)
  · left
    rw [pow_two, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    change (N : ℕ∞) ≤ weightedOrder w (f*f)
    rw [weightedOrder_mul]
    exact he.trans (add_le_add_right h _)

theorem weighted_blind {σ : Type} (w : σ → ℕ) (N : ℕ) (ε : Fin 4 → Bool)
    (x : Fin 4 → MvPowerSeries σ ℝ ⧸ MixedTest.cut ℝ w N) :
    channels (some ε) x = 0 ↔ channels none x = 0 := by
  constructor
  · intro h
    obtain ⟨orth, same⟩ := zero_profile h
    have hex : ∃ i, x i ^ 2 = 0 := by
      rcases cut_dichotomy w N _ _ (orth 0 1 (by decide)) with h0 | h1
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
    obtain ⟨a, ha⟩ := hex
    apply all_zero
    intro i j
    by_cases eq : i=j
    · subst j
      have si := same i a
      rw [ha,smul_zero] at si
      have sn : sg (ε i) ≠ 0 := by cases hq : ε i <;> norm_num [sg]
      rw [← pow_two]
      exact (smul_eq_zero.mp si).resolve_left sn
    exact orth i j eq
  · intro h
    exact all_zero _ (comparator_zero h)

theorem only_origin (m : Model) (x : W) : channels m x = 0 ↔ x = 0 := by
  have h : channels m (0 : W) = 0 := all_zero m (by intro i j; simp)
  exact ⟨fun h1 => channels_injective m (h1.trans h.symm), fun h1 => h1.symm ▸ h⟩

/-- Complete four-parameter comparison: one actual solution, equal radial loss,
identical eligibility on weighted jets, and different answers in the same D4. -/
theorem radial_separation :
    (∀ m, Function.Injective (channels (A := ℝ) m)) ∧
    (∀ m (x : W), channels m x = 0 ↔ x = 0) ∧
    (∀ m x, loss m x = 3 * radial x ^ 2 + radial x ^ 3) ∧
    (∀ {σ : Type} (w : σ → ℕ) (N : ℕ) (ε : Fin 4 → Bool)
      (x : Fin 4 → MvPowerSeries σ ℝ ⧸ MixedTest.cut ℝ w N),
        channels (some ε) x = 0 ↔ channels none x = 0) ∧
    Module.finrank ℝ D4 = 16 ∧
    (∀ x : Fin 4 → D4, channels (some pos) x = 0 ↔ channels none x = 0) ∧
    (∃ x : Fin 4 → D4, channels (some splitSigns) x = 0 ∧ channels none x ≠ 0) :=
  ⟨channels_injective, only_origin, radial_loss, fun {_} => weighted_blind,
    dimension_four, definite_vs_comparator, witness, split_detected⟩

end
end Radial
