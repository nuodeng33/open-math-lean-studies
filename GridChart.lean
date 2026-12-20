module
public import GridFace
@[expose] public section

/-! Rotate each of the six faces to the standard positive chart.
Strict interior rectangles make different addresses disjoint. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry.Grid
variable {v : ℝ≥0} {b : Point} {d i j : ℕ} {x : Hidden}

def front (i : ℕ) (x : Hidden) := if axis i = 0 then x.1 else if axis i = 1 then x.2.1 else x.2.2
def rest (i : ℕ) (x : Hidden) :=
  if axis i = 0 then x.2 else if axis i = 1 then (x.1,x.2.2) else (x.1,x.2.1)
def face (i : ℕ) : Hidden →ₗ[ℝ] Hidden where
  toFun x := (if high i then front i x else -(front i x), rest i x)
  map_add' a b := by
    by_cases h : high i <;> simp [h,front,rest] <;> split_ifs <;> simp <;> ring
  map_smul' a b := by
    by_cases h : high i <;> simp [h,front,rest]

theorem face_sq (i : ℕ) (x : Hidden) : norm₂ (face i x)^2 = norm₂ x^2 := by
  simp only [norm2_sq,face,LinearMap.coe_mk,AddHom.coe_mk,front,rest]
  split_ifs <;> simp <;> ring

def piece (i : ℕ) := face i ⁻¹' patch 64 (rect i)

theorem piece_cone (i : ℕ) : cone (piece i) := by
  intro c hc x
  rw [piece,mem_preimage,map_smul,patch_cone 64 (rect i) c hc]
  rfl

theorem piece_m (i : ℕ) : MeasurableSet (piece i) :=
  (patch_m (rect_m i)).preimage (face i).continuous_of_finiteDimensional.measurable

theorem piece_lower (hv : v ≠ 0) (hd : upper i ≤ d^2) :
    (448:ℝ)/(22*upper i*d) ≤ (hiddenLaw v).real (piece i) := by
  rw [piece,rotation_law hv (face_sq i) (patch_m (rect_m i))]
  exact patch_lower hv hd

def unitPiece (i : ℕ) (x : Hidden) := (face i x).1 = 64 ∧ (face i x).2 ∈ rect i

theorem rescaled (hx : x ∈ piece i) :
    ∃ c : ℝ, 0 < c ∧ unitPiece i (c • x) := by
  have hq := hx.1
  refine ⟨64/(face i x).1,div_pos (by norm_num) hq,?_⟩
  unfold unitPiece
  rw [map_smul,Prod.smul_fst,smul_eq_mul,div_mul_cancel₀ _ hq.ne']
  exact ⟨rfl,hx.2⟩

theorem unit_bounds (h : unitPiece i x) :
    (bound i 0).toHidden ≤ x ∧ x ≤ (bound i 2).toHidden := by
  obtain ⟨hh,h1,h2⟩ := h
  simp only [face,LinearMap.coe_mk,AddHom.coe_mk,rest,front,strip,mem_Ioo] at hh h1 h2
  simp only [bound,Box.toHidden,beq_iff_eq,Nat.add_zero]
  split_ifs at hh h1 h2 ⊢ <;>
    simp [coord,Prod.le_def] at hh h1 h2 ⊢ <;> grind

theorem unit_norm (h : unitPiece i x) :
    (lower i:ℝ) ≤ norm₂ x ^ 2 ∧ norm₂ x ^ 2 ≤ upper i := by
  rw [←face_sq i, norm2_sq,h.1]
  exact rect_sq h.2

theorem abs_front (hx : x ∈ piece i) :
    (face i x).1 = |front i x| := by
  have h : 0 < (face i x).1 := hx.1
  simp only [face,LinearMap.coe_mk,AddHom.coe_mk] at h ⊢
  split_ifs at h ⊢
  · exact (abs_of_pos h).symm
  · exact (abs_of_neg (neg_pos.mp h)).symm

theorem strict_max (hx : x ∈ piece i) :
    |(rest i x).1| < |front i x| ∧ |(rest i x).2| < |front i x| := by
  have he := abs_front hx
  have hc : 0 < (face i x).1 := hx.1
  have h1 := strip_bounds (Nat.mod_lt _ (by decide : 0 < 64)) hx.2.1
  have h2 := strip_bounds (Nat.mod_lt _ (by decide : 0 < 64)) hx.2.2
  have hp (z : ℝ) (hz : -64 < 64/(face i x).1 * z ∧ 64/(face i x).1 * z < 64) :
      |z| < |front i x| := by
    rw [←he,abs_lt]
    have hl := hz.1
    have hr := hz.2
    field_simp at hl hr
    constructor <;> linarith
  exact ⟨hp _ h1,hp _ h2⟩

theorem axis_eq (hi : i < 49152) (hj : j < 49152)
    (hx : x ∈ piece i) (hy : x ∈ piece j) : axis i = axis j := by
  have h₁ := strict_max hx
  have h₂ := strict_max hy
  have ha : axis i ≤ 2 := by unfold axis; omega
  have hb : axis j ≤ 2 := by unfold axis; omega
  unfold front rest at h₁ h₂
  split_ifs at h₁ h₂ <;> grind

theorem piece_unique (hi : i < 49152) (hj : j < 49152) (hp : positive i = positive j)
    (hx : x ∈ piece i) (hy : x ∈ piece j) : i = j := by
  have ha := axis_eq hi hj hx hy
  have hh : high i = high j := by
    have h₁ : 0 < (face i x).1 := hx.1
    have h₂ : 0 < (face j x).1 := hy.1
    simp only [face,LinearMap.coe_mk,AddHom.coe_mk,front,ha] at h₁ h₂
    by_cases h : high i <;> by_cases h' : high j <;> simp [h,h'] at h₁ h₂ ⊢ <;> linarith
  have he : face i x = face j x := by simp [face,front,rest,ha,hh]
  have h₁ : (64 / (face i x).1) • (face i x).2 ∈ rect i := hx.2
  rw [he] at h₁
  have hu := strip_unique h₁.1 hy.2.1
  have hw := strip_unique h₁.2 hy.2.2
  unfold axis at ha
  unfold high at hh
  unfold positive at hp
  unfold u at hu
  unfold w at hw
  have hq : (i/8192)%2 = (j/8192)%2 := by
    have hbeq : (i/8192)%2 = 1 ↔ (j/8192)%2 = 1 := by
      rw [←beq_iff_eq,hh,beq_iff_eq]
    omega
  have hr : i%2 = j%2 := by
    have hbeq : i%2 = 1 ↔ j%2 = 1 := by rw [←beq_iff_eq,hp,beq_iff_eq]
    omega
  omega

#print axioms piece_unique
end MAIS.CoinLine.Mixed.Geometry.Grid
