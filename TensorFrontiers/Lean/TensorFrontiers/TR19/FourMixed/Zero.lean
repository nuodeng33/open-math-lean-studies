module

public import TensorFrontiers.TR19.FourMixed.Contraction
public import TensorFrontiers.TR19.Hopf.Mixed

/-! Apply the three-sphere obstruction on an arbitrary first-mode plane.
All seven (in the motivating examples) output coordinates are odd in each
argument. Rescaling each of the nonzero inputs yields a unit product zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open StructureCompetition.BinaryMode (Vec basis_at finrank_vec orthogonal_image_basis)
open scoped Matrix RealInnerProductSpace

namespace TensorFrontiers.TR19.FourMixed

open Extension Reduction Pencil

variable {a b c p d : ℕ}

theorem peel_left (n : Fin d → ℕ) (T : Tensor (prepend a n)) (x : V a) (r : ℝ) :
    peel n (r • T) x = r • peel n T x := by
  have he (j : Index n) : fiber a n (r • T) j = r • fiber a n T j := rfl
  funext j
  rw [peel,he,dotProduct_smul]
  rfl

theorem peel_right (n : Fin d → ℕ) (T : Tensor (prepend a n)) (x : V a) (r : ℝ) :
    peel n T (r • x) = r • peel n T x := by
  funext j
  rw [peel,smul_dotProduct]
  rfl

theorem peel_cont {ι : Type} [TopologicalSpace ι] (n : Fin d → ℕ)
    {T : ι → Tensor (prepend a n)} {x : ι → V a}
    (hT : Continuous T) (hx : Continuous x) :
    Continuous fun w => peel n (T w) (x w) := by
  apply continuous_pi
  intro j
  apply continuous_finsetSum (f := fun i w => x w i * T w (idx a n (i,j))) Finset.univ
  intro i _
  exact ((continuous_apply i).comp hx).mul
    ((continuous_apply (idx a n (i,j))).comp hT)

def plane (u v : Vec a) (x : V 2) : V a := (x 0 • u + x 1 • v).ofLp

theorem plane_unit {u v : Vec a} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (ho : ⟪u,v⟫ = 0)
    {x : V 2} (hx : vecSq x = 1) : vecSq (plane u v x) = 1 := by
  rw [plane, Rigidity.sq_vec, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    ho, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]
  simpa [vecSq, Fin.sum_univ_two] using hx

private theorem plane_smul (u v : Vec a) (x : V 2) (r : ℝ) :
    plane u v (r • x) = r • plane u v x := by
  change ((r * x 0) • u + (r * x 1) • v).ofLp = (r • (x 0 • u + x 1 • v)).ofLp
  rw [smul_add,smul_smul,smul_smul]

/-- The vector-valued trilinear map represented by a four-mode tensor. -/
def output (T : Tensor ![a,b,c,p]) (x : V a) (y : V b) (z : V c) :
    V p := fun i => peel ![p] (peel ![c,p] (peel ![b,c,p] T x) y) z (singleton p i)

theorem out_cont (T : Tensor ![a,b,c,p]) :
    Continuous fun w : Hopf.Domain a b c => output T w.1 w.2.1 w.2.2 := by
  apply continuous_pi
  intro i
  exact (continuous_apply (singleton p i)).comp (peel_cont ![p]
    (peel_cont ![c,p] (peel_cont ![b,c,p] (continuous_const (y := T)) continuous_fst)
      continuous_snd.fst) continuous_snd.snd)

theorem out_x (T : Tensor ![a,b,c,p]) (x : V a) (y : V b) (z : V c) (r : ℝ) :
    output T (r • x) y z = r • output T x y z := by
  funext i
  rw [output,peel_right,peel_left,peel_left]
  rfl

theorem out_y (T : Tensor ![a,b,c,p]) (x : V a) (y : V b) (z : V c) (r : ℝ) :
    output T x (r • y) z = r • output T x y z := by
  funext i
  rw [output,peel_right,peel_left]
  rfl

theorem out_z (T : Tensor ![a,b,c,p]) (x : V a) (y : V b) (z : V c) (r : ℝ) :
    output T x y (r • z) = r • output T x y z := by
  funext i
  rw [output,peel_right]
  rfl

theorem output_zero {T : Tensor ![a,b,c,p]} {x : V a} {y : V b} {z : V c}
    (he : output T x y z = 0) :
    peel ![p] (peel ![c,p] (peel ![b,c,p] T x) y) z = 0 := by
  funext j
  obtain ⟨i,rfl⟩ := (singleton p).surjective j
  exact congrFun he i

/-- Coefficient of X Y^(b-1) Z^(c-1) in (X+Y+Z)^p over the two-element field. -/
def parity (b c p : ℕ) : Bool :=
  Hopf.coeff (List.ofFn (fun _ : Fin p => (true,true,true))) 1 (b-1) (c-1)

theorem plane_zero (hb : 0 < b) (hc : 0 < c) (hp : p = b + c - 1)
    (h : parity b c p = true) (T : Tensor ![a,b,c,p]) (u v : Vec a) :
    ∃ (x : V 2) (y : V b) (z : V c), vecSq x = 1 ∧ vecSq y = 1 ∧ vecSq z = 1 ∧
      peel ![p] (peel ![c,p] (peel ![b,c,p] T (plane u v x)) y) z = 0 := by
  have hcont : Continuous fun w : Hopf.Domain 2 b c => plane u v w.1 := by
    apply continuous_pi
    intro j
    change Continuous fun w : Hopf.Domain 2 b c => w.1 0 * u j + w.1 1 * v j
    fun_prop
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := Hopf.mixed_zero (by decide : 0 < 2) hb hc
    (fun _ : Fin p => (true,true,true)) (by omega) h (fun x => output T (plane u v x))
    ((out_cont T).comp (hcont.prodMk continuous_snd))
    (by
      intro x y z i
      have hh : plane u v (-x) = (-1 : ℝ) • plane u v x := by
        simpa only [neg_one_smul] using plane_smul u v x (-1)
      rw [hh,out_x]
      simp)
    (by
      intro x y z i
      simpa using congrFun (out_y T (plane u v x) y z (-1)) i)
    (by
      intro x y z i
      simpa using congrFun (out_z T (plane u v x) y z (-1)) i)
  obtain ⟨r,x',hr,hx',rfl⟩ := unit_scale x hx
  obtain ⟨s,y',hs,hy',rfl⟩ := unit_scale y hy
  obtain ⟨t,z',ht,hz',rfl⟩ := unit_scale z hz
  rw [plane_smul,out_x,out_y,out_z] at he
  refine ⟨x',y',z',hx',hy',hz',output_zero ?_⟩
  simpa only [smul_eq_zero,hr.ne',hs.ne',ht.ne',false_or] using he

end TensorFrontiers.TR19.FourMixed
