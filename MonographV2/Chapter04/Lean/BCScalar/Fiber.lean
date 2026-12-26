module

public import BCScalar.Seed

/-! PAIR-CHARTS. Distance is measured after moving the old space and product, with the target kept fixed. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

def oldSpace (x : Candidate s) (t : ℝ) : Set Coefficients :=
  {y | ∃ w ∈ V (s.prefix x.G x.D), y = coeffs (taylor t w)}

def product (x : Candidate s) (a t : ℝ) := coeffs (act a t (x.G*x.D))

def fiber {ι : Type} (p : ι → Coefficients) (v : ι → Set Coefficients) : Set Coefficients :=
  {y | ∃ i, ∃ w ∈ v i, y = p i + w}

structure Affine (s : Kind) where
  x : Candidate s
  a : ℝ
  t : ℝ
  ha : a ≠ 0

lemma old_nonempty (x : Candidate s) (t : ℝ) : (oldSpace x t).Nonempty :=
  ⟨_,0,(V _).zero_mem,rfl⟩

lemma coeffs_add (f g : ℝ[X]) : coeffs (f+g) = coeffs f + coeffs g := by
  have h : vec 32 (f+g) = vec 32 f + vec 32 g := by
    funext i;exact coeff_add ..
  rw [coeffs,coeffs,coeffs,h,map_add]

lemma act_add (f g : ℝ[X]) (a t : ℝ) :
    act a t (f+g) = act a t f + taylor t (a • g) := by
  rw [act,map_add,smul_add,act,map_smul]

lemma centered_fibers (s : Kind) :
    centeredSet s = fiber (fun x : Candidate s => coeffs (x.G*x.D)) (fun x => oldSpace x 0) := by
  ext y
  constructor
  · rintro ⟨x,u,rfl⟩
    refine ⟨x,_,⟨_,old_mem _ u,rfl⟩,?_⟩
    simp only [Candidate.value,terminal,taylor_zero,coeffs_add]
  rintro ⟨x,_,⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨u,hu⟩ := aux_exists hw
  exact ⟨x,u,by simp only [Candidate.value,terminal,taylor_zero,coeffs_add,hu]⟩

lemma full_fibers (s : Kind) :
    fullSet s = fiber (fun z : Affine s => product z.x z.a z.t) (fun z => oldSpace z.x z.t) := by
  ext y
  constructor
  · rintro ⟨x,u,a,t,ha,rfl⟩
    refine ⟨⟨x,a,t,ha⟩,_,⟨_,(V _).smul_mem a (old_mem _ u),rfl⟩,?_⟩
    simp only [Candidate.value,terminal,act_add,coeffs_add,product]
  rintro ⟨⟨x,a,t,ha⟩,_,⟨w,hw,rfl⟩,rfl⟩
  obtain ⟨u,hu⟩ := aux_exists ((V _).smul_mem a⁻¹ hw)
  exact ⟨x,u,a,t,ha,by simp only [Candidate.value,terminal,act_add,coeffs_add,product,hu,
    smul_inv_smul₀ ha]⟩

end
end MultiplicationBudget.BCScalar
