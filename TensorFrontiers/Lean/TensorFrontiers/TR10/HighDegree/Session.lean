module

public import TensorFrontiers.TR10.HighDegree.Action

/-! A stable basis of one frozen image gives a commuting family of limiting operators. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

variable {T : Tensor d n}

/-- A fixed set of interpolation inputs for one slot. -/
structure Session (F : Frame T r) (i : Fin d) (b : Space n) where
  c : Fin r → Config d n
  reg : (block (frozen F.m i b) c).det ≠ 0

variable {F : Frame T r} {i k : Fin d} {a b : Space n}

theorem session_of_spanning (h : Spanning F.m i b) : Nonempty (Session F i b) := by
  obtain ⟨c, hc⟩ := det_frame _ h
  exact ⟨⟨c, hc⟩⟩

namespace Session

variable (U : Session F i b)

def op : Space n →ₗ[ℂ] Sq r where
  toFun x := block (frozen F.m i x) U.c * (block (frozen F.m i b) U.c)⁻¹
  map_add' x y := by
    have e : block (frozen F.m i (x+y)) U.c =
        block (frozen F.m i x) U.c + block (frozen F.m i y) U.c := by
      ext j l
      simp only [block, of_apply, frozen, MultilinearMap.map_update_add, Matrix.add_apply,
        Pi.add_apply]
    rw [e, add_mul]
  map_smul' t x := by
    have e : block (frozen F.m i (t • x)) U.c = t • block (frozen F.m i x) U.c := by
      ext j l
      simp only [block, of_apply, frozen, MultilinearMap.map_update_smul, RingHom.id_apply,
        Matrix.smul_apply, Pi.smul_apply]
    rw [e, Matrix.smul_mul]
    rfl

theorem cont : Continuous U.op := by
  change Continuous (fun x => block (frozen F.m i x) U.c * (block (frozen F.m i b) U.c)⁻¹)
  refine Continuous.matrix_mul ?_ continuous_const
  refine continuous_matrix fun j l => ?_
  exact (continuous_apply j).comp ((packet_cont F.E).comp (continuous_const.update _ continuous_id))

@[simp] theorem base : U.op b = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr U.reg)

theorem sample_lim (x : Space n) : Tendsto
    (fun s => block (frozen (F.seq s) i x) U.c) atTop (𝓝 (block (frozen F.m i x) U.c)) :=
  block_lim U.c (g := fun s => frozen (F.seq s) i x) (f := frozen F.m i x)
    (fun _ => F.lim _)

include U in
theorem eventual_nz :
    ∀ᶠ s in atTop, ∀ j, F.A s j i ⬝ᵥ b ≠ 0 := by
  filter_upwards [(det_lim (U.sample_lim b)).eventually_ne U.reg] with s hs
  exact F.nonzero_slot s i b U.c hs

theorem raw_lim (x : Space n) :
    Tendsto (fun s => F.raw s i b x) atTop (𝓝 (U.op x)) := by
  have ht := (U.sample_lim x).mul (inv_lim (U.sample_lim b) U.reg)
  refine ht.congr' ?_
  filter_upwards [(det_lim (U.sample_lim b)).eventually_ne U.reg, U.eventual_nz] with s hs hv
  have he : frozen (F.seq s) i x =
      fun y => F.raw s i b x *ᵥ frozen (F.seq s) i b y :=
    funext (F.raw_step s i b x hv)
  change block (frozen (F.seq s) i x) U.c * (block (frozen (F.seq s) i b) U.c)⁻¹ = _
  rw [he, block_mul, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs),
    Matrix.mul_one]

theorem action (x : Space n) (w : Config d n) :
    F.m (Function.update w i x) = U.op x *ᵥ F.m (Function.update w i b) := by
  apply tendsto_nhds_unique (F.lim _)
  refine (mv_lim (U.raw_lim x) (F.lim _)).congr' ?_
  filter_upwards [U.eventual_nz] with s hs
  exact (F.raw_step s i b x hs w).symm

theorem at_word (w : Config d n) :
    F.m w = U.op (w i) *ᵥ F.m (Function.update w i b) := by
  simpa only [Function.update_eq_self] using U.action (w i) w

theorem commute (V : Session F k a) (x y : Space n) :
    Commute (U.op x) (V.op y) := by
  apply tendsto_nhds_unique ((U.raw_lim x).mul (V.raw_lim y))
  exact ((V.raw_lim y).mul (U.raw_lim x)).congr'
    (Eventually.of_forall fun s => (F.raw_comm s i k b a x y).eq.symm)

theorem rebase (x : Space n) (hx : (U.op x).det ≠ 0) : Nonempty (Session F i x) := by
  have he : frozen F.m i x = fun w => U.op x *ᵥ frozen F.m i b w := funext (U.action x)
  refine ⟨⟨U.c, ?_⟩⟩
  rw [he, block_mul, Matrix.det_mul]
  exact mul_ne_zero hx U.reg

theorem invertible (x : Space n) (hx : Spanning F.m i x) : (U.op x).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  change Function.Surjective (U.op x).mulVecLin
  rw [← LinearMap.range_eq_top]
  apply top_unique
  unfold Spanning at hx
  rw [← hx]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, rfl⟩
  exact ⟨F.m (Function.update w i b), (U.action x w).symm⟩

end Session

end TensorFrontiers.TR10.HighDegree
