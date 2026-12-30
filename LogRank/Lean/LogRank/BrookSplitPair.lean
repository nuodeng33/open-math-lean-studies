module

public import LogRank.BrookSplit
public import LogRank.SquareSlotSlice

/-! Duality with a supported physical polynomial, including exact split and product pairings. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet Compression
open scoped Classical

variable {Z I : Type} [Fintype Z] {d k n : ℕ}

def pair₁ (f : Key Z d → ℝ) : R₁ Z d →ₗ[ℝ] ℝ where
  toFun x := f ⬝ᵥ coeff₁ Z d x
  map_add' x y := by rw [map_add,dotProduct_add]
  map_smul' r x := by rw [map_smul,dotProduct_smul]; rfl

def pairCross (f g : Key Z (k+k) → ℝ) : R₂ Z k →ₗ[ℝ] ℝ where
  toFun x := tens (f ∘ widenWord) (g ∘ widenWord) ⬝ᵥ coeff₂ Z k x
  map_add' x y := by rw [map_add,dotProduct_add]
  map_smul' r x := by rw [map_smul,dotProduct_smul]; rfl

def pair₂ (f : Key Z (k+k) → ℝ) : R₂ Z k →ₗ[ℝ] ℝ := pairCross f f

theorem pair₁_apply (f : Key Z d → ℝ) (x : R₁ Z d) :
    pair₁ f x = f ⬝ᵥ coeff₁ Z d x := rfl

theorem pairCross_apply (f g : Key Z (k+k) → ℝ) (x : R₂ Z k) :
    pairCross f g x = ∑ a : Key Z k, ∑ b : Key Z k,
      f (widenWord a) * g (widenWord b) * coeff₂ Z k x (a,b) :=
  Fintype.sum_prod_type _

theorem coeff₁_prod (u : Fin n → R₁ Z d) :
    coeff₁ Z d (∏ i, u i) = mixChain (fun i => coeff₁ Z d (u i)) := by
  induction n with
  | zero => rw [Finset.prod_of_isEmpty,coeff₁_one,mixChain]
  | succ n ih => rw [Fin.prod_univ_succ,coeff₁_mul,chain_step,ih]

theorem pair₁_read (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (y : Tape I n) :
    pair₁ f (∏ i, (coeff₁ Z d).symm (H.col (y i))) = Square.read H f n y := by
  rw [pair₁_apply,coeff₁_prod]
  simp only [LinearEquiv.apply_symm_apply,Square.read]

theorem sum_widenWord {f : Key Z (k+k) → ℝ} (hf : DegreeLE f k)
    (h : Key Z (k+k) → ℝ) :
    (∑ a : Key Z k, f (widenWord a) * h (widenWord a)) = ∑ a, f a * h a := by
  apply Fintype.sum_of_injective widenWord
  · intro a b hab
    exact Subtype.ext (congrArg (fun c : Key Z (k+k) => c.val) hab)
  · intro a ha
    have hu : k < a.val.length := lt_of_not_ge fun ht => ha ⟨⟨a.val,ht⟩,rfl⟩
    rw [hf a hu,zero_mul]
  exact fun _ => rfl

variable {f g : Key Z (k+k) → ℝ}

theorem pairCross_left_mul_right (hf : DegreeLE f k) (hg : DegreeLE g k)
    (x y : R₁ Z (k+k)) :
    pairCross f g (left Z k x * right Z k y) = pair₁ f x * pair₁ g y := by
  rw [pairCross_apply,pair₁_apply,pair₁_apply,dotProduct,dotProduct,
    ← sum_widenWord hf (coeff₁ Z (k+k) x),← sum_widenWord hg (coeff₁ Z (k+k) y),
    Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [coeff₂_left_mul_right,mul_mul_mul_comm]

theorem pairCross_split (hf : DegreeLE f k) (hg : DegreeLE g k) (x : R₁ Z (k+k)) :
    pairCross f g (split Z k x) = pair₁ (concat f g) x := by
  rw [pairCross_apply,pair₁_apply,concat,dotProduct_comm,dotProduct_mulVec,
    dotProduct_comm (_ ᵥ* _),dotProduct,Fintype.sum_prod_type]
  simp only [tens,mul_assoc,← Finset.mul_sum]
  rw [← sum_widenWord hf (fun a => ∑ b, g b *
    ((coeff₁ Z (k+k) x ᵥ* merge Z (k+k)) (a,b)))]
  refine sum_congr rfl fun i _ => congrArg (f (widenWord i) * ·) ?_
  rw [← sum_widenWord hg (fun b => (coeff₁ Z (k+k) x ᵥ* merge Z (k+k)) (widenWord i,b))]
  refine sum_congr rfl fun j _ => congrArg (g (widenWord j) * ·) ?_
  rw [coeff₂_split]
  simp only [vecMul,dotProduct,mul_comm (coeff₁ _ _ x _) (merge _ _ _ _)]
  exact (merge_read (widenWord i) (widenWord j) (Nat.add_le_add i.property j.property)
    (coeff₁ Z (k+k) x)).symm

theorem pair₂_left_mul_right (hf : DegreeLE f k) (x y : R₁ Z (k+k)) :
    pair₂ f (left Z k x * right Z k y) = pair₁ f x * pair₁ f y :=
  pairCross_left_mul_right hf hf x y

theorem pair₂_split (hf : DegreeLE f k) (x : R₁ Z (k+k)) :
    pair₂ f (split Z k x) = pair₁ (concat f f) x :=
  pairCross_split hf hf x

end LogRank.Square.Fast.Brook
