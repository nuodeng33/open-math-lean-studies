module

public import RankCompetition.TR05.JetLifting

/-!
The two real parameters move a single block and its marked ordinary point.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {I K Q : Type} [Fintype I] [Fintype K] [Fintype Q] [DecidableEq K]
    {b : I → ℕ}

def ratio (q : ℕ) (k : Fin q) := (q : ℝ) / (k.val + 1) - 1

theorem ratio_inj (q : ℕ) : Function.Injective (ratio q) := by
  intro i j hij
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have he : (q:ℝ)/(i.val+1) = (q:ℝ)/(j.val+1) := sub_left_inj.mp hij
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have h : (i.val:ℝ) + 1 = (j.val:ℝ) + 1 := mul_left_cancel₀ hq.ne' he.symm
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

theorem ratio_center {q c : ℕ} (i : Fin q) (h : q = i.val+1+c) (s : ℝ) :
    (i.val+1:ℝ) * (s * ratio q i) = c*s := by
  unfold ratio
  rw [show (q:ℝ) = ((i.val+1+c:ℕ):ℝ) by exact_mod_cast h]
  push_cast
  field_simp
  ring

theorem ratio_nonneg {q : ℕ} (i : Fin q) : 0 ≤ ratio q i := by
  apply sub_nonneg.mpr
  exact (one_le_div (by positivity)).mpr (by exact_mod_cast i.isLt)

def terms (b : I → ℕ) (i : I) (p : Plane) (j : I) : Cost :=
  if i = j then extractAt (b i) p.1 p.2 else coeffs b j

def deform (A : Q → Finset K) (b : I → ℕ) (i : I)
    (p : Plane × Data b K) := total A (terms b i p.1) p.2

def baseAt (b : I → ℕ) (i : I) (p : Plane × Data b K) := value (p.2 i) p.1.1

theorem extract_poly (q : ℕ) (p : ℝ[X]) :
    IsPoly (fun x : Plane => extractAt q x.1 x.2 p) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add];exact hf.add hg
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,extract_C,extract_pow]
    exact (IsPoly.const _).mul (moment_poly q n)

omit [DecidableEq K] in
theorem deform_poly (A : Q → Finset K) (b : I → ℕ) (i : I) :
    PMap (deform A b i) := by
  apply total_poly A (fun p : Plane × Data b K => terms b i p.1) _ PMap.snd
  intro j p
  by_cases h : i = j
  · simp only [terms,h,ite_true]
    exact (extract_poly _ p).comp PMap.fst
  simp only [terms,ite_eq_right h]
  exact IsPoly.const _

omit [DecidableEq K] [Fintype I] in
theorem base_poly (i : I) : PMap (baseAt (K:=K) b i) := by
  apply poly_pi
  intro k
  simp only [baseAt,value,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine IsPoly.sum univ (z := fun j (p : Plane × Data b K) =>
    p.1.1 ^ j.val * p.2 i j k) fun j _ => ?_
  let l : Plane × Data b K →ₗ[ℝ] ℝ :=
    ⟨⟨fun x => x.2 i j k,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  have hf : IsPoly (fun p : Plane × Data b K => p.1.1) :=
    IsPoly.linear ((LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ Plane (Data b K)))
  exact (hf.pow j.val).mul (IsPoly.linear l)

omit [Fintype K] [Fintype Q] [DecidableEq K] in
theorem deform_center (A : Q → Finset K) (x : Data b K) (i : I) (hi : 0 < b i) (t : ℝ) :
    deform A b i ((t,0),x) = output A b x := by
  have he : terms b i (t,0) = coeffs b := by
    funext j
    refine LinearMap.ext fun p => ?_
    by_cases hj : i = j
    · subst j
      simp only [terms,ite_true,coeffs,lcoeff_apply]
      simpa only [Nat.sub_add_cancel hi] using extract_base (b i-1) t p
    simp [terms,hj]
  exact congrArg (fun L => total A L x) he

omit [DecidableEq K] in
theorem through_poly (A : Q → Finset K) (b : I → ℕ) (i : I) (a : ℝ) :
    PMap (through (deform A b i) a) := by
  have h : PMap (fun x : ℝ × Data b K => (x.1 • ((a,1) : Plane),x.2)) :=
    (PMap.smul PMap.fst.scalar (PMap.const _)).prod PMap.snd
  exact (deform_poly A b i).comp h

theorem capture_ray (A : Q → Finset K) (x : Data b K)
    (i : I) (j : Fin (b i)) (s : ℝ) :
    (marked A (mark (baseAt b i) (ratio (b i) j) (s,x))).range ≤
      tangentImage (through (deform A b i) (ratio (b i) j)) (s,x) := by
  let v := ratio (b i) j
  let G := through (deform A b i) v
  let l : Data b K → ℝ × Data b K := fun y => (s,y)
  have h₁ : DifferentiableAt ℝ G (l x) := (analytic_vector (through_poly A b i v) _).differentiableAt
  have h₂ : DifferentiableAt ℝ l x := by unfold l; fun_prop
  let c := b i - (j.val+1)
  have hq : b i = j.val+1+c := by dsimp [c];omega
  have hw : G ∘ l = total (b := b) A (terms b i (s*v,s)) := by
    funext u
    simp only [Function.comp_apply,G,through,ray,l,Prod.smul_mk,smul_eq_mul,mul_one,deform]
  have ht := capture A (terms b i (s*v,s)) x i hq
    (ratio_center j hq s) (by simp [terms,v])
  apply le_trans ht
  change tangentImage _ x ≤ tangentImage G (l x)
  rw [← hw]
  unfold tangentImage
  rw [fderiv_comp _ h₁ h₂]
  rintro _ ⟨w,rfl⟩
  exact ⟨_,rfl⟩

end RankCompetition.TR05.Jet
