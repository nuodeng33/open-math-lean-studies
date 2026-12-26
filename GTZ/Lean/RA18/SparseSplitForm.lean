module

public import RA18.SparseStrict
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Slack forms, contacts and minimum-cost obstructions. The comparison
in Minimum allows an arbitrary finite change in the number of rows. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι}

def cost (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (x : Fin r → ℝ) :=
  ∑ i, w i * ((A *ᵥ x) i)^2

def gap (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι) (x : Fin r → ℝ) :=
  (∑ i ∈ S, ((A *ᵥ x) i)^2) - cost A w x

def Obstructed (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop :=
  ∀ S : Finset ι, S.card = r → ∃ x : Fin r → ℝ, x ≠ 0 ∧ gap A w S x ≤ 0

structure Minimum (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop where
  full : Function.Injective A.mulVec
  pos : ∀ i, 0 < w i
  lost : Obstructed A w
  least : ∀ {κ : Type} [Fintype κ] (B : Matrix κ (Fin r) ℝ) (v : κ → ℝ),
    Function.Injective B.mulVec → (∀ i, 0 < v i) → Obstructed B v → ∑ i, w i ≤ ∑ j, v j

/-- An active label detects every nonzero null vector of a tight set.
This condition forces the nullspace to have dimension one. -/
structure Effective (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι) (i : ι) : Prop where
  card : S.card = r
  mem : i ∈ S
  psd : ∀ x, 0 ≤ gap A w S x
  tight : ∃ x : Fin r → ℝ, x ≠ 0 ∧ gap A w S x = 0
  detects : ∀ x : Fin r → ℝ, x ≠ 0 → gap A w S x = 0 → (A *ᵥ x) i ≠ 0

theorem cost_pos (ha : Function.Injective A.mulVec) (hw : ∀ i, 0 < w i)
    {x : Fin r → ℝ} (hx : x ≠ 0) : 0 < cost A w x := by
  have hx' : A *ᵥ x ≠ 0 := fun he => hx (ha (he.trans (A.mulVec_zero).symm))
  obtain ⟨i,hz⟩ := Function.ne_iff.mp hx'
  exact (mul_pos (hw i) (sq_pos_of_ne_zero hz)).trans_le (single_le_sum
    (f := fun j => w j * ((A *ᵥ x) j)^2)
    (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i))

omit [Fintype ι] in
theorem small_cut (A : Matrix ι (Fin r) ℝ) (hs : S.card < r) :
    ∃ x : Fin r → ℝ, x ≠ 0 ∧ ∀ i ∈ S, (A *ᵥ x) i = 0 := by
  by_contra! hn
  have hi : Function.Injective (cut A S).mulVec := by
    intro x y h
    by_contra he
    obtain ⟨i,hi,h'⟩ := hn (x-y) (sub_ne_zero.mpr he)
    have hz : cut A S *ᵥ (x-y) = 0 := by rw [mulVec_sub,h,sub_self]
    exact h' (congrFun hz ⟨i,hi⟩)
  have hc := LinearMap.finrank_le_finrank_of_injective (f := (cut A S).mulVecLin) hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_coe,Fintype.card_fin] at hc
  exact hs.not_ge hc

private def cross (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι)
    (x y : Fin r → ℝ) :=
  (∑ i ∈ S, (A *ᵥ x) i * (A *ᵥ y) i) - ∑ i, w i * ((A *ᵥ x) i * (A *ᵥ y) i)

private theorem quadratic (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι)
    (x y : Fin r → ℝ) (t : ℝ) :
    gap A w S (y+t • x) = gap A w S y + 2*t*cross A w S x y + t^2*gap A w S x := by
  have he (i : ι) : ((A *ᵥ (y+t • x)) i)^2 = ((A *ᵥ y) i)^2 +
      2*t*((A *ᵥ x) i * (A *ᵥ y) i) + t^2*((A *ᵥ x) i)^2 := by
    rw [mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul];ring
  have hf (i : ι) : w i*((A *ᵥ (y+t • x)) i)^2 = w i*((A *ᵥ y) i)^2 +
      2*t*(w i*((A *ᵥ x) i * (A *ᵥ y) i)) + t^2*(w i*((A *ᵥ x) i)^2) := by
    rw [he];ring
  unfold gap cost cross
  simp_rw [hf,he]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← mul_sum,← mul_sum]
  ring

theorem gap_translate (hp : ∀ x, 0 ≤ gap A w S x) {x : Fin r → ℝ}
    (hz : gap A w S x = 0) (y : Fin r → ℝ) (t : ℝ) :
    gap A w S (y+t • x) = gap A w S y := by
  have hc : cross A w S x y = 0 := by
    by_contra hn
    have h := hp (y + (-(gap A w S y+1)/(2*cross A w S x y)) • x)
    rw [quadratic,hz,mul_zero,add_zero] at h
    have hu : 2*(-(gap A w S y+1)/(2*cross A w S x y))*cross A w S x y =
        -(gap A w S y+1) := by field_simp
    linarith
  rw [quadratic,hc,hz,mul_zero,mul_zero,add_zero,add_zero]

theorem gap_zero (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι) :
    gap A w S 0 = 0 := by simp [gap,cost]

end RA18.Weight
