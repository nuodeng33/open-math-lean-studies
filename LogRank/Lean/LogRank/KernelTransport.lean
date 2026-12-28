module

public import LogRank.GaussianReadout

/-! Completing the square at two scales. Multiplying two Gram
factors gives an exact rectangular factorization. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}

def delta (a b : ℝ) := a*b/(a-b)

def shifted (a b : ℝ) (x u : Z → ℝ) := u - (a/(a-b)) • x
def offset (a b : ℝ) (y : Z → ℝ) := (-b/(a-b)) • y

theorem square_id (hab : b < a) (r s t : ℝ) :
    b*(t-s)^2 + (a-b)*(t - a/(a-b)*r - (-b/(a-b))*s)^2 =
     delta a b * (r-s)^2 + a*(t-r)^2 := by
  have hh := (sub_pos.mpr hab).ne'
  unfold delta
  field_simp
  ring

theorem g_cross (hab : b < a) (x y u : Z → ℝ) :
    gauss b u y * gauss (a-b) (shifted a b x u) (offset a b y) =
      gauss (delta a b) x y * gauss a u x := by
  simp only [gauss,← Real.exp_add,dotProduct,Finset.mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [shifted,offset,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [square_id hab (x i) (y i) (u i)]

theorem g_pair (a b : ℝ) (x u v : Z → ℝ) :
    gauss b u v * gauss (a-b) (shifted a b x u) (shifted a b x v) = gauss a u v := by
  simp only [gauss,shifted,sub_sub_sub_cancel_right,← Real.exp_add]
  congr 1
  ring

def tags (a b : ℝ) (z : X → Z → ℝ) : (X × X) ⊕ X → Z → ℝ :=
  Sum.elim (fun p => shifted a b (z p.1) (z p.2)) (fun x => offset a b (z x))

def repr (K : Matrix X X ℝ) (W : Matrix J X ℝ) := Wᵀ*W = K

omit [Fintype X] in
theorem rep_entry {K : Matrix X X ℝ} {W : Matrix J X ℝ} (h : repr K W) (i j) :
    ∑ p, W p i * W p j = K i j := congrFun (congrFun h i) j

theorem rep_pos {K : Matrix X X ℝ} (hk : K.PosSemidef) :
    ∃ W : Matrix X X ℝ, repr K W := by
  classical
  obtain ⟨W,hw,he⟩ := root_exists hk
  exact ⟨W,by rw [repr,sym hw,he]⟩

end LogRank.Angle
