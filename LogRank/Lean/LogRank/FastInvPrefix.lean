module

public import LogRank.FastInvLift
public import LogRank.FastInvCover

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z I : Type} [Fintype Z] {d s h k N : ℕ}

def headSlots (s : ℕ) : (h : ℕ) → Fin h ⊕ Fin s ≃ Fin (s+h)
  | 0 => (Equiv.sumComm _ _).trans finSumFinEquiv
  | h+1 => frontL (headSlots s h)

theorem blend_left_next (e : Fin h ⊕ Fin s ≃ Fin k) (i : I) (x : Tape I h) (y : Tape I s) :
    blend (frontL e) (Match.cons i x,y) = Match.cons i (blend e (x,y)) := by
  funext a
  obtain ⟨a,rfl⟩ := (frontL e).surjective a
  cases a with
  | inl j =>
    rw [blend_left]
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change x j = blend e (x,y) (e (.inl j))
      rw [blend_left]
  | inr j =>
    rw [blend_right]
    change y j = blend e (x,y) (e (.inr j))
    rw [blend_right]

theorem copy_cons (i : I) (x : Tape I h) :
    some ∘ Match.cons i x = Match.cons (some i) (some ∘ x) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem liftT_mark (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (x : Tape I h) (y : Tape (Option I) s) :
    mark (headSlots s h) (liftT r H f (s+h)) (some ∘ x) y =
      r^h * liftT r H (cuts H f h x) s y := by
  induction h generalizing f with
  | zero =>
    have he : blend (headSlots s 0) (some ∘ x,y) = y := by
      funext i
      exact blend_right (headSlots s 0) (some ∘ x) y i
    rw [mark,he,pow_zero,one_mul,cuts]
    rfl
  | succ h ih =>
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    change mark _ _ (some ∘ Match.cons i x) y =
      r^(h+1) * liftT r H (cuts H f _ (Match.cons i x)) s y
    rw [mark,headSlots,copy_cons,blend_left_next]
    erw [liftT_some,cuts_cons,pow_succ',mul_assoc]
    exact congrArg (r * ·) (ih _ _)

variable [Fintype I]

theorem poly_smul (u : Tape I k → ℝ) (a : ℝ) (g : I → ℂ) :
    poly (fun y => a * u y) g = (a:ℂ) * poly u g := by
  simp only [poly,Complex.ofReal_mul,mul_assoc,mul_sum]

theorem sqMean_smul (F : (I → ℂ) → ℂ) (a : ℝ) :
    sqMean N (fun g => (a:ℂ) * F g) = a^2 * sqMean N F := by
  simp only [sqMean,map_mul,Complex.normSq_ofReal,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem some_sum_le {F : Tape (Option I) h → ℝ} (hf : ∀ y, 0 ≤ F y) :
    (∑ y : Tape I h, F (some ∘ y)) ≤ ∑ y, F y := by
  have hi : Function.Injective (fun y : Tape I h => some ∘ y) :=
    fun _ _ hxy => funext fun i => Option.some.inj (congrFun hxy i)
  rw [← sum_image (f := F) hi.injOn]
  exact sum_le_univ_sum_of_nonneg hf

def energy (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (k N : ℕ) :=
  sqMean N (fun g => poly (liftT r H f k) g * poly (liftT r H f k) g)

theorem cuts_energy (r : ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (hk : s+h = k) (hn : k+k ≤ N) :
    (r^h)^4 * (∑ x : Tape I h, ∑ y : Tape I h, sqMean N (fun g =>
      poly (liftT r H (cuts H f h x) s) g * poly (liftT r H (cuts H f h y) s) g)) ≤
    energy r H f k N := by
  subst k
  have ht := mark_bound hn (headSlots s h) (liftT_inv r H f (s+h))
  apply le_trans _ ht
  refine le_trans ?_ (some_sum_le (fun _ => sum_nonneg fun _ _ => sqMean_nn _))
  rw [mul_sum]
  refine sum_le_sum fun x _ => le_trans ?_ (some_sum_le fun _ => sqMean_nn _)
  rw [mul_sum]
  refine sum_le_sum fun y _ => le_of_eq ?_
  have hq (u : Tape I h) (g : Option I → ℂ) :
      poly (mark (headSlots s h) (liftT r H f (s+h)) (some ∘ u)) g =
        ((r^h:ℝ):ℂ) * poly (liftT r H (cuts H f h u) s) g := by
    rw [funext (liftT_mark r H f u),poly_smul]
  simp only [hq]
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,← sqMean_smul]
  congr 1
  funext g
  rw [Complex.ofReal_pow]
  ring

end LogRank.Square.Fast
