import O4V2Sublevel
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Data.Rat.Encodable
import Mathlib.FieldTheory.PrimitiveElement

/-! Executable exact polynomial code. No floating point or numerical oracle.
Identities are checked by rational interpolation; strict signs use rational
error bounds proved convergent for every fixed expression. -/
open scoped Topology
open Filter Set Polynomial
namespace MAIS.O4.V2.Exact

inductive T (ι : Type) where
  | lit (r : ℚ)
  | var (i : ι)
  | add (p q : T ι)
  | mul (p q : T ι)
deriving Encodable

abbrev U := T Unit

namespace T
variable {ι κ : Type}

def sub (v : ι → T κ) : T ι → T κ
  | .lit q => .lit q
  | .var i => v i
  | .add p q => .add (p.sub v) (q.sub v)
  | .mul p q => .mul (p.sub v) (q.sub v)

noncomputable def val (x : ι → ℝ) : T ι → ℝ
  | .lit q => q
  | .var i => x i
  | .add p q => p.val x + q.val x
  | .mul p q => p.val x * q.val x

theorem sub_val (p : T ι) (v : ι → T κ) (x : κ → ℝ) :
    (p.sub v).val x = p.val (fun i => (v i).val x) := by
  induction p <;> simp only [sub,val, *]

theorem from_mv (p : MvPolynomial ι ℚ) : ∃ e : T ι, ∀ x, e.val x = MvPolynomial.aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨.lit r,fun x => by simp [val]⟩
  | add _ _ hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    exact ⟨.add f g,fun x => by rw [val,hf,hg,map_add]⟩
  | mul_X _ i hp =>
    obtain ⟨f,hf⟩ := hp
    exact ⟨.mul f (.var i),fun x => by rw [val,val,hf,map_mul,MvPolynomial.aeval_X]⟩
end T

namespace T

def rat (x : ℚ) : U → ℚ
  | .lit q => q
  | .var _ => x
  | .add p q => p.rat x + q.rat x
  | .mul p q => p.rat x * q.rat x

noncomputable def poly : U → ℚ[X]
  | .lit q => C q
  | .var _ => X
  | .add p q => p.poly + q.poly
  | .mul p q => p.poly * q.poly

def deg : U → ℕ
  | .lit _ => 0
  | .var _ => 1
  | .add p q => max p.deg q.deg
  | .mul p q => p.deg + q.deg

noncomputable def real (p : U) (x : ℝ) := p.val (fun _ => x)
theorem rat_spec (p : U) (x : ℚ) : p.rat x = p.poly.eval x := by
  induction p <;> simp [rat,poly, *]

theorem deg_spec (p : U) : p.poly.natDegree ≤ p.deg := by
  induction p with
  | lit r => simp [poly,deg]
  | var => simp [poly,deg]
  | add p q hp hq => exact (natDegree_add_le _ _).trans (max_le_max hp hq)
  | mul p q hp hq => exact natDegree_mul_le.trans (Nat.add_le_add hp hq)

theorem real_spec (p : U) (x : ℝ) : p.real x = aeval x p.poly := by
  unfold real
  induction p <;> simp [T.val,poly, *]

theorem rat_real (p : U) (x : ℚ) : (p.rat x : ℝ) = p.real x := by
  unfold real
  induction p <;> simp [T.val,rat, *]

theorem cont (p : U) : Continuous p.real := by
  simp_rw [show p.real = fun x => (p.poly.map (algebraMap ℚ ℝ)).eval x from
    funext fun x => by rw [real_spec,eval_map_algebraMap]]
  exact Polynomial.continuous _

theorem from_poly (P : ℚ[X]) : ∃ p : U, p.poly = P := by
  induction P using Polynomial.induction_on with
  | C r => exact ⟨.lit r,rfl⟩
  | add p q hp hq =>
    obtain ⟨f,rfl⟩ := hp
    obtain ⟨g,rfl⟩ := hq
    exact ⟨.add f g,rfl⟩
  | monomial n c h =>
    obtain ⟨f,hf⟩ := h
    exact ⟨.mul f (.var ()),by rw [poly,hf,poly,pow_succ,mul_assoc]⟩

def equal (p q : U) : Bool :=
  decide (∀ i : Fin (max p.deg q.deg + 1), p.rat i.val = q.rat i.val)

theorem equal_spec (p q : U) : p.equal q = true ↔ p.poly = q.poly := by
  simp only [equal,decide_eq_true_eq,rat_spec]
  constructor
  · intro h
    apply sub_eq_zero.mp
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f:=fun i : Fin (max p.deg q.deg + 1) => (i.val : ℚ))
      (Nat.cast_injective.comp Fin.val_injective) (fun i => ?_) ?_
    · rw [eval_sub,sub_eq_zero]; exact h i
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le_max p.deg_spec q.deg_spec))
  · intro h i
    rw [h]

def err (l u : ℚ) : U → ℚ
  | .lit _ => 0
  | .var _ => u-l
  | .add p q => p.err l u + q.err l u
  | .mul p q => p.err l u * q.err l u + p.err l u * |q.rat l| + |p.rat l| * q.err l u

noncomputable def bound (l u : ℝ) : U → ℝ
  | .lit _ => 0
  | .var _ => u-l
  | .add p q => p.bound l u + q.bound l u
  | .mul p q => p.bound l u * q.bound l u + p.bound l u * |q.real l| + |p.real l| * q.bound l u

theorem bound_rat (p : U) (l u : ℚ) : (p.err l u : ℝ) = p.bound l u := by
  induction p <;> simp [bound,err, *,rat_real]

theorem bound_zero (p : U) (l : ℝ) : p.bound l l = 0 := by
  induction p <;> simp [bound, *]

theorem bound_cont (p : U) : Continuous (fun z : ℝ × ℝ => p.bound z.1 z.2) := by
  induction p with
  | lit => exact continuous_const
  | var => exact continuous_snd.sub continuous_fst
  | add _ _ hp hq => exact hp.add hq
  | mul p q hp hq => exact ((hp.mul hq).add (hp.mul (q.cont.comp continuous_fst).abs)).add ((p.cont.comp continuous_fst).abs.mul hq)

theorem bound_le (p : U) {x l u : ℝ} (hx : x ∈ Icc l u) : |p.real x - p.real l| ≤ p.bound l u := by
  induction p with
  | lit r => simp [bound,real,T.val]
  | var => exact (abs_of_nonneg (sub_nonneg.mpr hx.1)).trans_le (sub_le_sub hx.2 le_rfl)
  | add p q hp hq =>
    change |p.real x + q.real x - (p.real l + q.real l)| ≤ p.bound l u + q.bound l u
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | mul p q hp hq =>
    change |p.real x * q.real x - p.real l * q.real l| ≤ _
    rw [show p.real x * q.real x - p.real l * q.real l =
      (p.real x-p.real l)*(q.real x-q.real l) + (p.real x-p.real l)*q.real l +
       p.real l*(q.real x-q.real l) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul,bound]
    exact add_le_add (add_le_add (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp))
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _))) (mul_le_mul_of_nonneg_left hq (abs_nonneg _))

def positive (p : U) (l u : ℚ) : Bool := decide (p.err l u < p.rat l)

theorem positive_sound (p : U) {l u : ℚ} (hp : p.positive l u = true)
    {x : ℝ} (hx : x ∈ Icc (l:ℝ) (u:ℝ)) : 0 < p.real x := by
  have h : ((p.err l u:ℚ):ℝ) < (p.rat l:ℝ) :=
    Rat.cast_lt.mpr (of_decide_eq_true hp)
  rw [rat_real,bound_rat] at h
  linarith [(abs_lt.mp ((p.bound_le hx).trans_lt h)).1]

theorem positive_complete (p : U) {x : ℝ} (hx : 0 < p.real x) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 (x,x), ∀ l u : ℚ, z = ((l : ℝ),(u : ℝ)) → p.positive l u = true := by
  have he := (p.bound_cont).continuousAt.eventually_lt
    (p.cont.comp continuous_fst).continuousAt (x₀:=(x,x))
    (by simpa only [bound_zero,Function.comp_apply] using hx)
  filter_upwards [he] with z hz
  rintro l u rfl
  exact decide_eq_true (Rat.cast_lt (K:=ℝ) |>.mp (by rw [bound_rat,rat_real]; exact hz))
#print axioms equal_spec
#print axioms positive_sound
#print axioms positive_complete
end T
end MAIS.O4.V2.Exact
