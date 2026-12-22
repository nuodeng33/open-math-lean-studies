module

public import StructureCompetition.MomentComparison.Reverse

/-! Exact dual membership and its application to rank-one receiving targets. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {K : Cone E} {L : Cone F} {Φ : Sym E →ₗ[ℝ] Sym F}

/-- Closedness plus trace duality lets us test against all forms nonnegative on the cone. -/
theorem in_moments_iff {Z : Sym E} :
    Z ∈ K.moments ↔ ∀ Q : Sym E, PositiveOn K Q → 0 ≤ observe Q Z := by
  refine ⟨fun h Q hq => K.positive_iff.mp hq _ h,?_⟩
  intro h
  by_contra he
  obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_point_closed K.moments_convex K.moments_closed he
  let Q : Sym E := traceEquiv.symm f.toLinearMap
  have hp (W : Sym E) : observe Q W = f W :=
    DFunLike.congr_fun (traceEquiv.apply_symm_apply f.toLinearMap) W
  have hn : c < 0 := by simpa using hc _ K.moments_zero
  have hq : PositiveOn K Q := by
    apply K.positive_iff.mpr
    intro W hw
    rw [hp]
    by_contra! h'
    have ht : 0 ≤ c/f W := div_nonneg_of_nonpos hn.le h'.le
    have hh := hc _ (K.moments_scale hw ht)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ h'.ne] at hh
    exact lt_irrefl _ hh
  exact (hf.trans hn).not_ge ((h Q hq).trans_eq (hp Z))

theorem preserves_dual :
    Preserves K L Φ ↔ ∀ Q : Sym F, PositiveOn L Q → PositiveOn K (pull Φ Q) := by
  refine ⟨fun h _ => h.pull_positive,?_⟩
  intro h Z hz
  apply in_moments_iff.mpr
  intro Q hq
  rw [← observe_pull]
  exact K.positive_iff.mp (h Q hq) _ hz

lemma PSD.kills {Z : Sym E} (hz : PSD Z) {x : E} (he : quad (Z : Op E) x = 0) :
    (Z : Op E) x = 0 := by
  simpa using lower_eigen (Sym.self Z) (a := 0) (x := x)
    (by intro z; simpa using hz z) (by simpa using he)

lemma quad_sum {ι : Type*} [Fintype ι] (Z : ι → Sym E) (x : E) :
    quad ((∑ i, Z i : Sym E) : Op E) x = ∑ i, quad (Z i : Op E) x := by
  simp only [← Cone.observation,map_sum]

lemma psd_in_line {p : E} (hp : ‖p‖ = 1) {ι : Type*} [Fintype ι] {Z : ι → Sym E}
    (hz : ∀ i, PSD (Z i)) (he : ∑ i, Z i = atom p) (i : ι) (x : E) :
    (Z i : Op E) x = ⟪p,(Z i : Op E) x⟫ • p := by
  let v := orthPart p ((Z i : Op E) x)
  have hv : ⟪p,v⟫ = 0 := orthogonal hp _
  have hs : ∑ j, quad (Z j : Op E) v = 0 := by
    rw [← quad_sum,he,atom_val,quad_outer,hv]
    simp
  have hv' := (hz i).kills
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hz j v)).mp hs i (Finset.mem_univ i))
  have hi : ⟪(Z i : Op E) x,v⟫ = 0 := by
    rw [show ⟪(Z i : Op E) x,v⟫ = ⟪x,(Z i : Op E) v⟫ from (Sym.self (Z i)).isSymmetric _ _,
      hv',inner_zero_right]
  have hv0 : ⟪v,v⟫ = 0 := by
    unfold v orthPart at *
    rw [inner_sub_left,real_inner_smul_left,hv,hi]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hv0)

theorem rank_one_iff {p : E} (hp : ‖p‖ = 1) : atom p ∈ K.moments ↔ p ∈ K.carrier := by
  refine ⟨fun hm => ?_,K.atom_mem⟩
  obtain ⟨n,u,_,hu,he⟩ := K.finite_moments hm
  have ht := congrArg tr he
  simp only [map_sum,tr_atom,hp,one_pow] at ht
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ht.trans_ne one_ne_zero)
  have hl := psd_in_line hp (fun j => PSD.atom (u j)) he i (u i)
  rw [atom_val,outer_apply,real_inner_self_eq_norm_sq,real_inner_smul_right,mul_smul] at hl
  have hr : u i = ⟪p,u i⟫ • p := by
    have nz : ‖u i‖^2 ≠ 0 := hi
    calc
      _ = (‖u i‖^2)⁻¹ • (‖u i‖^2 • u i) := (inv_smul_smul₀ nz _).symm
      _ = (‖u i‖^2)⁻¹ • (‖u i‖^2 • ⟪p,u i⟫ • p) := congrArg (fun y : E => (‖u i‖^2)⁻¹ • y) hl
      _ = _ := inv_smul_smul₀ nz _
  have hn : ⟪p,u i⟫ ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at hr
    simp [hr] at hi
  have hv : ⟪p,u i⟫ • p ∈ K.carrier := hr ▸ hu i
  simpa only [inv_smul_smul₀ hn] using K.smul ⟪p,u i⟫⁻¹ hv

end

end StructureCompetition.MomentComparison
