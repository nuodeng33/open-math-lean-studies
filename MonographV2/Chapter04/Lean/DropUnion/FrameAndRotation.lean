module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-! DROP-FLAG §§1–2, §5; DROP-B Result & §4; DROP-UNION intro & §3:
Euclidean polynomial space `Π₃₂ ≅ ℝ³³`, degree-drop hyperplane `Π₃₁`, Stiefel manifold `V₈(ℝ³³)`
and orthogonal Grassmannian projectors `Gr₈(ℝ³³)` / `Gr₈(Π₃₁)`, degree-drop sphere `S²⁴`,
Taylor flag dilation limit (§1), missed-target projection + Gram–Schmidt Stiefel retraction (§2),
and Rodriguez shortest-rotation Stiefel/Grassmannian retraction from any unit perpendicular section (§5). -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric
noncomputable section

/-- Coefficient space `Π₃₂ ≅ ℝ³³` of real polynomials of degree at most `32` (`0..32`). -/
abbrev E32 := Fin 33 → ℝ

/-- Space `ℝ^{33 × 33}` of `33 × 33` real linear operators / orthogonal projectors on `Π₃₂`. -/
abbrev Mat33 := Fin 33 → Fin 33 → ℝ

/-- Matrix-vector product on `Π₃₂ ≅ ℝ³³`. -/
def matVec33 (A : Mat33) (x : E32) : E32 :=
  fun r => ∑ c : Fin 33, A r c * x c

/-- Matrix-matrix product on `ℝ^{33 × 33}`. -/
def matMul33 (A B : Mat33) : Mat33 :=
  fun r c => ∑ k : Fin 33, A r k * B k c

/-- Matrix transpose on `ℝ^{33 × 33}`. -/
def matTr33 (A : Mat33) : Mat33 :=
  fun r c => A c r

/-- Membership in the degree-drop hyperplane `Π₃₁ = {x ∈ Π₃₂ | x₃₂ = 0}`. -/
def inPi31 (x : E32) : Prop :=
  x (Fin.last 32) = 0

/-- Standard Euclidean inner product on `Π₃₂ ≅ ℝ³³`. -/
def dot33 (x y : E32) : ℝ :=
  ∑ k : Fin 33, x k * y k

/-- Squared Euclidean norm on `Π₃₂ ≅ ℝ³³`. -/
def normSq33 (x : E32) : ℝ :=
  dot33 x x

/-- Euclidean norm on `Π₃₂ ≅ ℝ³³`. -/
def norm33 (x : E32) : ℝ :=
  Real.sqrt (normSq33 x)

/-- Standard basis vector `e_k` (`X^k`) in `Π₃₂`. -/
def ebasis (k : Fin 33) : E32 :=
  fun j => if j = k then 1 else 0

/-- The top degree-32 unit vector `X³²`. -/
def e32 : E32 :=
  ebasis (Fin.last 32)

/-- Orthonormal 8-frames `V₈(Π₃₂)`: ordered 8-tuples of pairwise orthonormal vectors in `Π₃₂`. -/
def IsFrame8 (F : Fin 8 → E32) : Prop :=
  ∀ i j : Fin 8, dot33 (F i) (F j) = if i = j then 1 else 0

/-- Orthonormal 8-frames contained in the degree-drop hyperplane `Π₃₁`: `V₈(Π₃₁)`. -/
def IsFrame8Pi31 (F : Fin 8 → E32) : Prop :=
  IsFrame8 F ∧ ∀ i : Fin 8, inPi31 (F i)

/-- Orthogonal projector `P_W ∈ ℝ^{33 × 33}` onto the 8-plane spanned by an orthonormal 8-frame,
representing points of the Grassmannian `Gr₈(Π₃₂)` canonically as rank-8 symmetric idempotents. -/
def projOfFrame (F : Fin 8 → E32) : Mat33 :=
  fun r c => ∑ i : Fin 8, F i r * F i c

/-- Grassmannian `Gr₈(Π₃₂)` as the set of orthogonal projectors of orthonormal 8-frames. -/
def Gr8 : Set Mat33 :=
  projOfFrame '' {F | IsFrame8 F}

/-- Degree-drop Grassmannian `Gr₈(Π₃₁)` as orthogonal projectors of 8-frames in `Π₃₁`. -/
def Gr8Pi31 : Set Mat33 :=
  projOfFrame '' {F | IsFrame8Pi31 F}

/-- The 24-dimensional unit degree-drop sphere `S²⁴ ⊂ Π₃₁ ⊖ Π₆` (DROP-FLAG §2). -/
def DropSphere24 : Set E32 :=
  {P | (∀ k : Fin 33, k.val ≤ 6 → P k = 0) ∧ inPi31 P ∧ normSq33 P = 1}

/-- The framed degree-drop sphere embedding `s(P) = (1, X, …, X⁶, P) ∈ V₈(Π₃₁)` (DROP-FLAG §2). -/
def sphereFrame (P : E32) : Fin 8 → E32 :=
  fun i => if h : i.val < 7 then ebasis ⟨i.val, by omega⟩ else P

private lemma cont_sum_finset {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun a : α => ∑ i ∈ (∅ : Finset ι), f i a) = (fun _ => (0 : ℝ)) := by
      funext a; simp
    rw [heq]
    exact continuous_const
  | @insert j s hjs ih =>
    have hj : Continuous (f j) := hf j (Finset.mem_insert_self j s)
    have hs : Continuous (fun a => ∑ i ∈ s, f i a) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun a => ∑ i ∈ insert j s, f i a) = (fun a => f j a + ∑ i ∈ s, f i a) := by
      funext a; exact Finset.sum_insert hjs
    rw [heq]
    exact hj.add hs

private lemma contOn_sum_finset {α ι : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun a : α => ∑ i ∈ (∅ : Finset ι), f i a) = (fun _ => (0 : ℝ)) := by
      funext a; simp
    rw [heq]
    exact continuousOn_const
  | @insert j s hjs ih =>
    have hj : ContinuousOn (f j) S := hf j (Finset.mem_insert_self j s)
    have hs : ContinuousOn (fun a => ∑ i ∈ s, f i a) S :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun a => ∑ i ∈ insert j s, f i a) = (fun a => f j a + ∑ i ∈ s, f i a) := by
      funext a; exact Finset.sum_insert hjs
    rw [heq]
    exact hj.add hs

private lemma contOn_sum_E32 {α ι : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι)
    {f : ι → α → E32} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) S := by
  rw [continuousOn_pi]
  intro k
  have heq : (fun a => (∑ i ∈ s, f i a) k) = (fun a => ∑ i ∈ s, f i a k) := by
    funext a; simp
  rw [heq]
  exact contOn_sum_finset s (fun i hi => (continuous_apply k).comp_continuousOn (hf i hi))

lemma dot33_comm (x y : E32) : dot33 x y = dot33 y x := by
  unfold dot33
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma dot33_add_left (x y z : E32) : dot33 (x + y) z = dot33 x z + dot33 y z := by
  unfold dot33
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => by simp [Pi.add_apply, add_mul]

lemma dot33_add_right (x y z : E32) : dot33 x (y + z) = dot33 x y + dot33 x z := by
  rw [dot33_comm x, dot33_add_left, dot33_comm y, dot33_comm z]

lemma dot33_sub_left (x y z : E32) : dot33 (x - y) z = dot33 x z - dot33 y z := by
  unfold dot33
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by simp [Pi.sub_apply, sub_mul]

lemma dot33_sub_right (x y z : E32) : dot33 x (y - z) = dot33 x y - dot33 x z := by
  rw [dot33_comm x, dot33_sub_left, dot33_comm y, dot33_comm z]

lemma dot33_smul_left (c : ℝ) (x y : E32) : dot33 (c • x) y = c * dot33 x y := by
  unfold dot33
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by simp [Pi.smul_apply, mul_assoc]

lemma dot33_smul_right (c : ℝ) (x y : E32) : dot33 x (c • y) = c * dot33 x y := by
  rw [dot33_comm x, dot33_smul_left, dot33_comm y]

lemma normSq33_nonneg (x : E32) : 0 ≤ normSq33 x := by
  unfold normSq33 dot33
  exact Finset.sum_nonneg fun k _ => mul_self_nonneg (x k)

lemma normSq33_eq_zero_iff (x : E32) : normSq33 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hall : ∀ k ∈ (Finset.univ : Finset (Fin 33)), x k * x k = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (x k))).mp h
    ext k
    exact mul_self_eq_zero.mp (hall k (Finset.mem_univ k))
  · rintro rfl
    simp [normSq33, dot33]

lemma dot33_ebasis_left (k : Fin 33) (x : E32) : dot33 (ebasis k) x = x k := by
  unfold dot33 ebasis
  simp

lemma dot33_ebasis_right (x : E32) (k : Fin 33) : dot33 x (ebasis k) = x k := by
  rw [dot33_comm, dot33_ebasis_left]

lemma dot33_e32_right (x : E32) : dot33 x e32 = x (Fin.last 32) :=
  dot33_ebasis_right x (Fin.last 32)

lemma normSq33_ebasis (k : Fin 33) : normSq33 (ebasis k) = 1 := by
  unfold normSq33
  rw [dot33_ebasis_left]
  simp [ebasis]

lemma normSq33_e32 : normSq33 e32 = 1 :=
  normSq33_ebasis (Fin.last 32)

lemma cont_dot33 {α : Type*} [TopologicalSpace α] {f g : α → E32}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => dot33 (f a) (g a)) := by
  unfold dot33
  exact cont_sum_finset Finset.univ fun k _ =>
    ((continuous_apply k).comp hf).mul ((continuous_apply k).comp hg)

lemma cont_projOfFrame : Continuous projOfFrame := by
  unfold projOfFrame
  refine continuous_pi fun r => continuous_pi fun c => cont_sum_finset Finset.univ fun i _ => ?_
  have hFi : Continuous (fun F : Fin 8 → E32 => F i) := continuous_apply i
  exact ((continuous_apply r).comp hFi).mul ((continuous_apply c).comp hFi)

/-- `sphereFrame` embeds the degree-drop sphere `S²⁴` into `V₈(Π₃₁)` (DROP-FLAG §2). -/
theorem sphereFrame_isFrame8Pi31 {P : E32} (hP : P ∈ DropSphere24) :
    IsFrame8Pi31 (sphereFrame P) := by
  obtain ⟨hlow, hpi, hunit⟩ := hP
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · unfold sphereFrame
    by_cases hi : i.val < 7
    · by_cases hj : j.val < 7
      · simp only [hi, hj, ↓reduceDIte, dot33_ebasis_left, ebasis]
        by_cases hij : i = j
        · subst hij; simp
        · have hval : (⟨i.val, by omega⟩ : Fin 33) ≠ ⟨j.val, by omega⟩ := by
            intro h
            have hv : i.val = j.val := congrArg (Fin.val : Fin 33 → ℕ) h
            exact hij (Fin.ext hv)
          simp [hij, hval]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte, dot33_ebasis_left]
        have hle : (⟨i.val, by omega⟩ : Fin 33).val ≤ 6 := by dsimp; omega
        exact hlow ⟨i.val, by omega⟩ hle
    · by_cases hj : j.val < 7
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte, dot33_ebasis_right]
        have hle : (⟨j.val, by omega⟩ : Fin 33).val ≤ 6 := by dsimp; omega
        exact hlow ⟨j.val, by omega⟩ hle
      · have hij : i = j := Fin.ext (by omega)
        subst hij
        simp [hi, normSq33] at hunit ⊢
        exact hunit
  · unfold sphereFrame inPi31
    by_cases hi : i.val < 7
    · simp only [hi, ↓reduceDIte, ebasis]
      have hne : Fin.last 32 ≠ (⟨i.val, by omega⟩ : Fin 33) := by
        intro h
        have h1 : (Fin.last 32).val = i.val := congrArg (Fin.val : Fin 33 → ℕ) h
        change 32 = i.val at h1
        omega
      split_ifs with h
      · exact (hne h).elim
      · rfl
    · simp only [hi, ↓reduceDIte]
      exact hpi

/-- DROP-FLAG §1 (Taylor dilation flag convergence):
For any target `P ∈ Π₃₁` and any upper-triangular flag basis `v_i(t) = t^i e_i + t^{i+1} R_i(t)`
(`i < 7`) and `v_7(t) = t^7 (P + t e₃₂ + t R_7(t))` with uniformly bounded remainders `‖R_i(t)‖ ≤ M`,
rescaling `v_i(t)` by `t^{-i}` converges as `t → 0` (`t ≠ 0`) to `(1, X, …, X⁶, P)`. -/
theorem taylor_flag_dilation_tendsto (P : E32)
    (R : Fin 8 → ℝ → E32) (M : ℝ) (hM : ∀ i t, ∀ k, |R i t k| ≤ M) :
    let v : ℝ → Fin 8 → E32 := fun t i =>
      if h : i.val < 7 then
        (t ^ i.val) • ebasis ⟨i.val, by omega⟩ + (t ^ (i.val + 1)) • R i t
      else
        (t ^ 7) • (P + t • e32 + t • R i t)
    Tendsto (fun t : ℝ => fun i : Fin 8 => (t ^ i.val)⁻¹ • v t i)
      (𝓝[≠] (0 : ℝ)) (𝓝 (sphereFrame P)) := by
  intro v
  rw [tendsto_pi_nhds]
  intro i
  rw [tendsto_pi_nhds]
  intro k
  have hM_nn : 0 ≤ M := (abs_nonneg (R 0 0 0)).trans (hM 0 0 0)
  by_cases hi : i.val < 7
  · have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ((t ^ i.val)⁻¹ • v t i) k = ebasis ⟨i.val, by omega⟩ k + t * R i t k := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hpow : t ^ i.val ≠ 0 := pow_ne_zero i.val ht
      dsimp [v]
      simp only [hi, ↓reduceDIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [pow_succ]
      field_simp [hpow]
    rw [tendsto_congr' heq]
    unfold sphereFrame
    simp only [hi, ↓reduceDIte]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (M + 1), div_pos hε (by linarith only [hM_nn]), fun t _ ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
    calc |t| * |R i t k| ≤ |t| * M := mul_le_mul_of_nonneg_left (hM i t k) (abs_nonneg t)
      _ ≤ |t| * (M + 1) := mul_le_mul_of_nonneg_left (by linarith only []) (abs_nonneg t)
      _ < (ε / (M + 1)) * (M + 1) := mul_lt_mul_of_pos_right ht (by linarith only [hM_nn])
      _ = ε := div_mul_cancel₀ ε (by linarith only [hM_nn])
  · have hi7 : i.val = 7 := by omega
    have heq : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        ((t ^ i.val)⁻¹ • v t i) k = P k + t * (e32 k + R i t k) := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      have hpow : t ^ 7 ≠ 0 := pow_ne_zero 7 ht
      dsimp [v]
      simp only [hi, ↓reduceDIte, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [hi7]
      field_simp [hpow]
      ring
    rw [tendsto_congr' heq]
    unfold sphereFrame
    simp only [hi, ↓reduceDIte]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨ε / (M + 2), div_pos hε (by linarith only [hM_nn]), fun t _ ht => ?_⟩
    rw [Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul]
    have he32_le : |e32 k| ≤ 1 := by
      unfold e32 ebasis; split_ifs <;> norm_num
    have hsum_le : |e32 k + R i t k| ≤ M + 1 := by
      have htri := abs_add_le (e32 k) (R i t k)
      have hr := hM i t k
      linarith only [htri, he32_le, hr]
    calc |t| * |e32 k + R i t k|
        ≤ |t| * (M + 1) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg t)
      _ ≤ |t| * (M + 2) := mul_le_mul_of_nonneg_left (by linarith only []) (abs_nonneg t)
      _ < (ε / (M + 2)) * (M + 2) := mul_lt_mul_of_pos_right ht (by linarith only [hM_nn])
      _ = ε := div_mul_cancel₀ ε (by linarith only [hM_nn])

/-- Oblique projection onto `Π₃₁` along a degree-32 vector `p` (`p₃₂ ≠ 0`) (DROP-FLAG §2). -/
def projAlong (p x : E32) : E32 :=
  x - (x (Fin.last 32) / p (Fin.last 32)) • p

lemma projAlong_inPi31 {p : E32} (hp : p (Fin.last 32) ≠ 0) (x : E32) :
    inPi31 (projAlong p x) := by
  unfold inPi31 projAlong
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_cancel₀ _ hp, sub_self]

lemma projAlong_eq_self_of_inPi31 (p : E32) {x : E32} (hx : inPi31 x) :
    projAlong p x = x := by
  unfold projAlong
  rw [hx, zero_div, zero_smul, sub_zero]

/-- Recursive Gram–Schmidt orthonormalization of an 8-tuple of vectors in `Π₃₂`. -/
def gsStep : (n : ℕ) → (Fin 8 → E32) → E32
  | 0, G =>
      let w := G 0
      (norm33 w)⁻¹ • w
  | n + 1, G =>
      if h : n + 1 < 8 then
        let raw := G ⟨n + 1, h⟩
        let w := raw - ∑ j : Fin (n + 1), dot33 raw (gsStep j.val G) • gsStep j.val G
        (norm33 w)⁻¹ • w
      else 0
termination_by n => n

def gramSchmidt8 (G : Fin 8 → E32) : Fin 8 → E32 :=
  fun i => gsStep i.val G

private def gsStep_raw (n : ℕ) (h : n < 8) (G : Fin 8 → E32) : E32 :=
  match n with
  | 0 => G 0
  | m + 1 => G ⟨m + 1, h⟩ - ∑ j : Fin (m + 1), dot33 (G ⟨m + 1, h⟩) (gsStep j.val G) • gsStep j.val G

private lemma gsStep_eq_raw (n : ℕ) (h : n < 8) (G : Fin 8 → E32) :
    gsStep n G = (norm33 (gsStep_raw n h G))⁻¹ • gsStep_raw n h G := by
  cases n with
  | zero => simp [gsStep, gsStep_raw]
  | succ m => simp [gsStep, gsStep_raw, h]

private lemma gsStep_low_comb (G : Fin 8 → E32) :
    ∀ k, k < 8 → ∃ c : Fin 8 → ℝ,
      (∀ idx : Fin 8, k < idx.val → c idx = 0) ∧
      gsStep k G = ∑ idx : Fin 8, c idx • G idx := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [gsStep_eq_raw k hk G]
    let α := (norm33 (gsStep_raw k hk G))⁻¹
    cases k with
    | zero =>
      refine ⟨fun idx => if idx.val = 0 then α else 0, fun idx hgt => ?_, ?_⟩
      · have hne : idx.val ≠ 0 := by omega
        simp [hne]
      · simp only [gsStep_raw]
        rw [Finset.sum_eq_single (0 : Fin 8)]
        · simp [α]; rfl
        · intro idx _ hne
          have hval : idx.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [hval]
        · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
    | succ r =>
      have hsub : ∀ j : Fin (r + 1), ∃ c : Fin 8 → ℝ,
          (∀ idx : Fin 8, r < idx.val → c idx = 0) ∧
          gsStep j.val G = ∑ idx : Fin 8, c idx • G idx := by
        intro j
        obtain ⟨cj, hcj_hi, hcj_eq⟩ := ih j.val (by omega) (by omega)
        exact ⟨cj, fun idx hgt => hcj_hi idx (by omega), hcj_eq⟩
      choose cj hcj_hi hcj_eq using hsub
      let d : Fin (r + 1) → ℝ := fun j => dot33 (G ⟨r + 1, hk⟩) (gsStep j.val G)
      refine ⟨fun idx => α * ((if idx = ⟨r + 1, hk⟩ then 1 else 0) -
          ∑ j : Fin (r + 1), d j * cj j idx), fun idx hgt => ?_, ?_⟩
      · have hne : idx ≠ ⟨r + 1, hk⟩ := by
          intro h; subst h; dsimp at hgt; omega
        have hsum0 : ∑ j : Fin (r + 1), d j * cj j idx = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hcj_hi j idx (by omega), mul_zero]
        simp [hne, hsum0]
      · ext p
        simp only [gsStep_raw, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
        change α * (G ⟨r + 1, hk⟩ p - ∑ j : Fin (r + 1), d j * gsStep j.val G p) =
          ∑ idx : Fin 8, α * ((if idx = ⟨r + 1, hk⟩ then 1 else 0) -
            ∑ j : Fin (r + 1), d j * cj j idx) * G idx p
        have hG_lead : G ⟨r + 1, hk⟩ p =
            ∑ idx : Fin 8, (if idx = ⟨r + 1, hk⟩ then (1 : ℝ) else 0) * G idx p := by
          rw [Finset.sum_eq_single ⟨r + 1, hk⟩]
          · simp
          · intro idx _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hG_sum : ∑ j : Fin (r + 1), d j * gsStep j.val G p =
            ∑ idx : Fin 8, (∑ j : Fin (r + 1), d j * cj j idx) * G idx p := by
          trans ∑ j : Fin (r + 1), ∑ idx : Fin 8, d j * (cj j idx * G idx p)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcj_eq j]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        rw [hG_lead, hG_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring

private lemma gsStep_raw_ne_zero_of_li {G : Fin 8 → E32}
    (hli : LinearIndependent ℝ G) :
    ∀ n (h : n < 8), gsStep_raw n h G ≠ 0 := by
  intro n h hzero
  cases n with
  | zero =>
    simp only [gsStep_raw] at hzero
    exact hli.ne_zero 0 hzero
  | succ m =>
    have hsub : ∀ j : Fin (m + 1), ∃ c : Fin 8 → ℝ,
        (∀ idx : Fin 8, m < idx.val → c idx = 0) ∧
        gsStep j.val G = ∑ idx : Fin 8, c idx • G idx := by
      intro j
      obtain ⟨cj, hcj_hi, hcj_eq⟩ := gsStep_low_comb G j.val (by omega)
      exact ⟨cj, fun idx hgt => hcj_hi idx (by omega), hcj_eq⟩
    choose cj hcj_hi hcj_eq using hsub
    let d : Fin (m + 1) → ℝ := fun j => dot33 (G ⟨m + 1, h⟩) (gsStep j.val G)
    let a : Fin 8 → ℝ := fun idx =>
      (if idx = ⟨m + 1, h⟩ then 1 else 0) - ∑ j : Fin (m + 1), d j * cj j idx
    have ha_zero : ∑ idx : Fin 8, a idx • G idx = 0 := by
      ext p
      have hp := congrFun hzero p
      simp only [gsStep_raw, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hp
      change ∑ idx : Fin 8, a idx * G idx p = 0
      have hG_lead : G ⟨m + 1, h⟩ p =
          ∑ idx : Fin 8, (if idx = ⟨m + 1, h⟩ then (1 : ℝ) else 0) * G idx p := by
        rw [Finset.sum_eq_single ⟨m + 1, h⟩]
        · simp
        · intro idx _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hG_sum : ∑ j : Fin (m + 1), d j * gsStep j.val G p =
          ∑ idx : Fin 8, (∑ j : Fin (m + 1), d j * cj j idx) * G idx p := by
        trans ∑ j : Fin (m + 1), ∑ idx : Fin 8, d j * (cj j idx * G idx p)
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcj_eq j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      trans G ⟨m + 1, h⟩ p - ∑ j : Fin (m + 1), d j * gsStep j.val G p
      · dsimp [a]
        rw [hG_lead, hG_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      · exact hp
    have ha_val := Fintype.linearIndependent_iff.mp hli a ha_zero ⟨m + 1, h⟩
    have ha_one : a ⟨m + 1, h⟩ = 1 := by
      dsimp [a]
      have hsum0 : ∑ j : Fin (m + 1), d j * cj j ⟨m + 1, h⟩ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hcj_hi j ⟨m + 1, h⟩ (by dsimp; omega), mul_zero]
      simp [hsum0]
    linarith only [ha_val, ha_one]

private lemma gsStep_orthonormal {G : Fin 8 → E32} (hli : LinearIndependent ℝ G) :
    IsFrame8 (gramSchmidt8 G) := by
  have horth : ∀ n (hn : n < 8), normSq33 (gsStep n G) = 1 ∧
      ∀ m < n, dot33 (gsStep n G) (gsStep m G) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hne := gsStep_raw_ne_zero_of_li hli n hn
      have hnsq_pos : 0 < normSq33 (gsStep_raw n hn G) :=
        lt_of_le_of_ne (normSq33_nonneg _) (Ne.symm ((normSq33_eq_zero_iff _).not.mpr hne))
      have hn_pos : 0 < norm33 (gsStep_raw n hn G) := Real.sqrt_pos.mpr hnsq_pos
      have hunit : normSq33 (gsStep n G) = 1 := by
        rw [gsStep_eq_raw n hn G]
        unfold normSq33
        rw [dot33_smul_left, dot33_smul_right, ← mul_assoc]
        change (norm33 (gsStep_raw n hn G))⁻¹ * (norm33 (gsStep_raw n hn G))⁻¹ *
          normSq33 (gsStep_raw n hn G) = 1
        have hsq : norm33 (gsStep_raw n hn G) ^ 2 = normSq33 (gsStep_raw n hn G) :=
          Real.sq_sqrt hnsq_pos.le
        field_simp [hn_pos.ne']
        exact hsq.symm
      refine ⟨hunit, fun m hm => ?_⟩
      cases n with
      | zero => omega
      | succ k =>
        rw [gsStep_eq_raw (k + 1) hn G, dot33_smul_left]
        suffices hraw0 : dot33 (gsStep_raw (k + 1) hn G) (gsStep m G) = 0 by
          rw [hraw0, mul_zero]
        simp only [gsStep_raw, dot33_sub_left]
        have hsum_dot : dot33 (∑ j : Fin (k + 1),
            dot33 (G ⟨k + 1, hn⟩) (gsStep j.val G) • gsStep j.val G) (gsStep m G) =
            dot33 (G ⟨k + 1, hn⟩) (gsStep m G) := by
          trans ∑ j : Fin (k + 1), dot33 (G ⟨k + 1, hn⟩) (gsStep j.val G) *
              dot33 (gsStep j.val G) (gsStep m G)
          · unfold dot33
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            trans ∑ idx : Fin 33, ∑ j : Fin (k + 1),
                (∑ k_1 : Fin 33, G ⟨k + 1, hn⟩ k_1 * gsStep j.val G k_1) *
                (gsStep j.val G idx * gsStep m G idx)
            · refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
          · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (k + 1))]
            · dsimp
              have hm1 := (ih m (by omega) (by omega)).1
              unfold normSq33 at hm1
              rw [hm1, mul_one]
            · intro j _ hjm
              have hne_val : j.val ≠ m := fun h => hjm (Fin.ext h)
              rcases lt_trichotomy j.val m with hlt | heq | hgt
              · have ho := (ih m (by omega) (by omega)).2 j.val hlt
                rw [dot33_comm (gsStep j.val G) (gsStep m G), ho, mul_zero]
              · exact (hne_val heq).elim
              · have ho := (ih j.val (by omega) (by omega)).2 m hgt
                rw [ho, mul_zero]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        change dot33 (G ⟨k + 1, hn⟩) (gsStep m G) -
          dot33 (∑ j : Fin (k + 1), dot33 (G ⟨k + 1, hn⟩) (gsStep j.val G) • gsStep j.val G) (gsStep m G) = 0
        rw [hsum_dot, sub_self]
  intro i j
  unfold gramSchmidt8
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hij : i ≠ j := fun h => by subst h; omega
    simp only [hij, ↓reduceIte]
    rw [dot33_comm]
    exact (horth j.val j.isLt).2 i.val hlt
  · have hij : i = j := Fin.ext heq
    subst hij
    simp only [↓reduceIte]
    exact (horth i.val i.isLt).1
  · have hij : i ≠ j := fun h => by subst h; omega
    simp only [hij, ↓reduceIte]
    exact (horth i.val i.isLt).2 j.val hgt

private lemma gsStep_inPi31 {G : Fin 8 → E32} (hpi : ∀ i, inPi31 (G i)) :
    ∀ i, inPi31 (gramSchmidt8 G i) := by
  have hall : ∀ n (hn : n < 8), inPi31 (gsStep n G) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rw [gsStep_eq_raw n hn G]
      unfold inPi31
      simp only [Pi.smul_apply, smul_eq_mul]
      cases n with
      | zero =>
        have h0 : G 0 (Fin.last 32) = 0 := hpi 0
        simp only [gsStep_raw]
        rw [h0, mul_zero]
      | succ m =>
        simp only [gsStep_raw, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hm1 : G ⟨m + 1, hn⟩ (Fin.last 32) = 0 := hpi ⟨m + 1, hn⟩
        have hsum0 : ∑ j : Fin (m + 1),
            dot33 (G ⟨m + 1, hn⟩) (gsStep j.val G) * gsStep j.val G (Fin.last 32) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hj0 : gsStep j.val G (Fin.last 32) = 0 := ih j.val (by omega) (by omega)
          rw [hj0, mul_zero]
        rw [hm1, hsum0, sub_zero, mul_zero]
  intro i
  exact hall i.val i.isLt

private lemma gramSchmidt8_id_of_frame {F : Fin 8 → E32} (hF : IsFrame8 F) :
    gramSchmidt8 F = F := by
  have hall : ∀ n (hn : n < 8), gsStep n F = F ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rw [gsStep_eq_raw n hn F]
      have hraw : gsStep_raw n hn F = F ⟨n, hn⟩ := by
        cases n with
        | zero => rfl
        | succ m =>
          simp only [gsStep_raw]
          have hsum0 : ∑ j : Fin (m + 1), dot33 (F ⟨m + 1, hn⟩) (gsStep j.val F) • gsStep j.val F = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [ih j.val (by omega) (by omega)]
            have hne : (⟨m + 1, hn⟩ : Fin 8) ≠ ⟨j.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            have hd := hF ⟨m + 1, hn⟩ ⟨j.val, by omega⟩
            simp only [hne, ↓reduceIte] at hd
            rw [hd, zero_smul]
          rw [hsum0, sub_zero]
      rw [hraw]
      have h1 : normSq33 (F ⟨n, hn⟩) = 1 := by simpa [normSq33] using hF ⟨n, hn⟩ ⟨n, hn⟩
      have hn1 : norm33 (F ⟨n, hn⟩) = 1 := by unfold norm33; rw [h1, Real.sqrt_one]
      rw [hn1, inv_one, one_smul]
  ext i k
  unfold gramSchmidt8
  rw [hall i.val i.isLt]

private lemma contOn_gramSchmidt8 {S : Set (Fin 8 → E32)}
    (hli : ∀ G ∈ S, LinearIndependent ℝ G) :
    ContinuousOn gramSchmidt8 S := by
  rw [continuousOn_pi]
  intro i
  suffices hall : ∀ n (hn : n < 8), ContinuousOn (fun G => gsStep n G) S by
    exact hall i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hcont_raw : ContinuousOn (fun G => gsStep_raw n hn G) S := by
      cases n with
      | zero => exact (continuous_apply (0 : Fin 8)).continuousOn
      | succ m =>
        have hc_top : ContinuousOn (fun G : Fin 8 → E32 => G ⟨m + 1, hn⟩) S :=
          (continuous_apply (⟨m + 1, hn⟩ : Fin 8)).continuousOn
        refine hc_top.sub (contOn_sum_E32 Finset.univ fun j _ => ?_)
        have ihj := ih j.val (by omega) (by omega)
        have hdot : ContinuousOn (fun G => dot33 (G ⟨m + 1, hn⟩) (gsStep j.val G)) S := by
          unfold dot33
          refine contOn_sum_finset Finset.univ fun k _ => ?_
          exact ((continuous_apply k).comp_continuousOn hc_top).mul
            ((continuous_apply k).comp_continuousOn ihj)
        exact hdot.smul ihj
    have hcont_norm : ContinuousOn (fun G => (norm33 (gsStep_raw n hn G))⁻¹) S := by
      apply ContinuousOn.inv₀
      · unfold norm33 normSq33 dot33
        refine Continuous.comp_continuousOn Real.continuous_sqrt ?_
        refine contOn_sum_finset Finset.univ fun k _ => ?_
        have hk := (continuous_apply k).comp_continuousOn hcont_raw
        exact hk.mul hk
      · intro G hG h0
        unfold norm33 at h0
        have hnsq := (Real.sqrt_eq_zero (normSq33_nonneg _)).mp h0
        exact gsStep_raw_ne_zero_of_li (hli G hG) n hn ((normSq33_eq_zero_iff _).mp hnsq)
    have heq : Set.EqOn (fun G => gsStep n G)
        (fun G => (norm33 (gsStep_raw n hn G))⁻¹ • gsStep_raw n hn G) S :=
      fun G _ => gsStep_eq_raw n hn G
    exact (hcont_norm.smul hcont_raw).congr heq

private lemma projAlong_li_of_not_mem_span {p : E32}
    {F : Fin 8 → E32} (hF : IsFrame8 F) (hmiss : p ∉ Submodule.span ℝ (Set.range F)) :
    LinearIndependent ℝ (fun i : Fin 8 => projAlong p (F i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let v := ∑ i : Fin 8, c i • F i
  let lam := ∑ i : Fin 8, c i * (F i (Fin.last 32) / p (Fin.last 32))
  have hv_eq : v = lam • p := by
    ext k
    have hck := congrFun hc k
    simp only [projAlong, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      Pi.zero_apply] at hck
    dsimp [v, lam]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsplit : ∑ x : Fin 8, c x * (F x k - F x (Fin.last 32) / p (Fin.last 32) * p k) =
        (∑ x : Fin 8, c x * F x k) -
          (∑ x : Fin 8, c x * (F x (Fin.last 32) / p (Fin.last 32))) * p k := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit] at hck
    exact sub_eq_zero.mp hck
  have hlam0 : lam = 0 := by
    by_contra hne
    have hv_mem : v ∈ Submodule.span ℝ (Set.range F) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hp_mem : p ∈ Submodule.span ℝ (Set.range F) := by
      have : lam⁻¹ • v = p := by rw [hv_eq, inv_smul_smul₀ hne]
      rw [← this]
      exact Submodule.smul_mem _ _ hv_mem
    exact hmiss hp_mem
  rw [hlam0, zero_smul] at hv_eq
  intro i
  have hd : dot33 v (F i) = 0 := by rw [hv_eq]; simp [dot33]
  have hd_eq : dot33 v (F i) = c i := by
    dsimp [v]
    trans ∑ j : Fin 8, c j * dot33 (F j) (F i)
    · unfold dot33
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      trans ∑ x : Fin 33, ∑ j : Fin 8, c j * (F j x * F i x)
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
    · rw [Finset.sum_eq_single i]
      · simp [hF i i]
      · intro j _ hji; simp [hF j i, hji]
      · intro hnot; exact (hnot (Finset.mem_univ i)).elim
  linarith only [hd, hd_eq]

/-- DROP-FLAG §2 (Missed-target Stiefel retraction):
If an exact-degree-32 vector `p` (`p₃₂ ≠ 0`) misses the 8-plane of every frame `F ∈ Ω_hat`,
then projecting along `p` onto `Π₃₁` followed by Gram–Schmidt defines a continuous map
`Ω_hat → V₈(Π₃₁)` that fixes `sphereFrame P` for every `P ∈ DropSphere24`. -/
theorem stiefel_retraction_of_missed_target {Ω_hat : Set (Fin 8 → E32)}
    (hΩ : ∀ F ∈ Ω_hat, IsFrame8 F)
    {p : E32} (hp : p (Fin.last 32) ≠ 0)
    (hmiss : ∀ F ∈ Ω_hat, p ∉ Submodule.span ℝ (Set.range F)) :
    let Ψ : (Fin 8 → E32) → (Fin 8 → E32) := fun F => gramSchmidt8 (fun i => projAlong p (F i))
    ContinuousOn Ψ Ω_hat ∧
      (∀ F ∈ Ω_hat, IsFrame8Pi31 (Ψ F)) ∧
      (∀ P ∈ DropSphere24, Ψ (sphereFrame P) = sphereFrame P) := by
  intro Ψ
  let projMap : (Fin 8 → E32) → (Fin 8 → E32) := fun F i => projAlong p (F i)
  have hcont_proj : Continuous projMap := by
    refine continuous_pi fun i => continuous_pi fun k => ?_
    unfold projMap projAlong
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hFi : Continuous (fun F : Fin 8 → E32 => F i) := continuous_apply i
    exact ((continuous_apply k).comp hFi).sub
      ((((continuous_apply (Fin.last 32)).comp hFi).div_const (p (Fin.last 32))).mul
        (continuous_const : Continuous fun _ : Fin 8 → E32 => p k))
  have hli_img : ∀ G ∈ projMap '' Ω_hat, LinearIndependent ℝ G := by
    intro G hG
    rcases hG with ⟨F, hF, rfl⟩
    exact projAlong_li_of_not_mem_span (hΩ F hF) (hmiss F hF)
  refine ⟨(contOn_gramSchmidt8 hli_img).comp hcont_proj.continuousOn (mapsTo_image projMap Ω_hat),
    fun F hF => ?_, fun P hP => ?_⟩
  · refine ⟨gsStep_orthonormal (projAlong_li_of_not_mem_span (hΩ F hF) (hmiss F hF)), ?_⟩
    exact gsStep_inPi31 (fun i => projAlong_inPi31 hp (F i))
  · obtain ⟨hFs, hFpi⟩ := sphereFrame_isFrame8Pi31 hP
    have hproj_id : (fun i => projAlong p (sphereFrame P i)) = sphereFrame P := by
      funext i
      exact projAlong_eq_self_of_inPi31 p (hFpi i)
    dsimp [Ψ]
    rw [hproj_id]
    exact gramSchmidt8_id_of_frame hFs

/-- DROP-FLAG §2 (All-target coverage criterion from non-retractability of the degree-drop sphere):
If `sphereFrame '' DropSphere24 ⊆ Ω_hat` and no continuous map `Ω_hat → V₈(Π₃₁)` restricts to the
identity on `sphereFrame '' DropSphere24`, then every vector `p ∈ Π₃₂` of exact degree `32`
lies in the 8-plane of at least one frame `F ∈ Ω_hat`. -/
theorem all_degree32_covered_of_no_sphere_retraction {Ω_hat : Set (Fin 8 → E32)}
    (hΩ : ∀ F ∈ Ω_hat, IsFrame8 F)
    (hno_retr : ¬ ∃ Ψ : (Fin 8 → E32) → (Fin 8 → E32),
      ContinuousOn Ψ Ω_hat ∧
      (∀ F ∈ Ω_hat, IsFrame8Pi31 (Ψ F)) ∧
      (∀ P ∈ DropSphere24, Ψ (sphereFrame P) = sphereFrame P)) :
    ∀ p : E32, p (Fin.last 32) ≠ 0 → ∃ F ∈ Ω_hat, p ∈ Submodule.span ℝ (Set.range F) := by
  intro p hp
  by_contra hall_miss
  push Not at hall_miss
  obtain ⟨hc, hf, hs⟩ := stiefel_retraction_of_missed_target hΩ hp hall_miss
  exact hno_retr ⟨_, hc, hf, hs⟩

/-- Explicit shortest planar rotation `R(u, e) : ℝ³³ → ℝ³³` sending a unit vector `u` (`u ≠ -e`)
to the unit vector `e` while fixing `(span {u, e})⊥` identically (DROP-FLAG §5, DROP-B §4). -/
def rodriguez (u e x : E32) : E32 :=
  x - (dot33 (u + e) x / (1 + dot33 u e)) • (u + e) + (2 * dot33 u x) • e

lemma rodriguez_self {e : E32} (he : normSq33 e = 1) (x : E32) :
    rodriguez e e x = x := by
  unfold rodriguez
  have hee : dot33 e e = 1 := he
  have hue : dot33 (e + e) x = 2 * dot33 e x := by rw [dot33_add_left]; ring
  rw [hee, hue]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma rodriguez_perp_to_target {u e x : E32}
    (he : normSq33 e = 1) (hden : 1 + dot33 u e ≠ 0) (hux : dot33 u x = 0) :
    dot33 e (rodriguez u e x) = 0 := by
  unfold rodriguez
  have hee : dot33 e e = 1 := he
  simp only [dot33_add_left, dot33_add_right, dot33_sub_right, dot33_smul_right,
    hux, hee, dot33_comm e u]
  field_simp [hden]
  ring

lemma rodriguez_isometry {u e : E32}
    (hu : normSq33 u = 1) (he : normSq33 e = 1) (hden : 1 + dot33 u e ≠ 0)
    (x y : E32) :
    dot33 (rodriguez u e x) (rodriguez u e y) = dot33 x y := by
  unfold rodriguez
  have huu : dot33 u u = 1 := hu
  have hee : dot33 e e = 1 := he
  simp only [dot33_add_left, dot33_add_right, dot33_sub_left, dot33_sub_right,
    dot33_smul_left, dot33_smul_right]
  simp only [huu, hee, dot33_comm e u, dot33_comm x u, dot33_comm x e]
  field_simp [hden]
  ring

private lemma cauchy_schwarz33_unit {u e : E32} (hu : normSq33 u = 1) (he : normSq33 e = 1)
    (hne : u ≠ -e) : 0 < 1 + dot33 u e := by
  have hsum_pos : 0 < normSq33 (u + e) := by
    have hnz : u + e ≠ 0 := by
      intro h0
      apply hne
      ext k
      have := congrFun h0 k
      simp only [Pi.add_apply, Pi.zero_apply] at this
      simp only [Pi.neg_apply]
      linarith only [this]
    exact lt_of_le_of_ne (normSq33_nonneg _) (Ne.symm ((normSq33_eq_zero_iff _).not.mpr hnz))
  unfold normSq33 at hsum_pos
  rw [dot33_add_left, dot33_add_right, dot33_add_right, dot33_comm e u] at hsum_pos
  have hu1 : dot33 u u = 1 := hu
  have he1 : dot33 e e = 1 := he
  linarith only [hsum_pos, hu1, he1]

/-- Any unit perpendicular section `u(F)` agreeing with `e₃₂ = X³²` on the degree-drop locus `D_hat`
never hits `-e₃₂` anywhere on `Ω_hat`, because `u(F) = -e₃₂` would force `F ⊂ Π₃₁` (`F ∈ D_hat`)
where `u(F) = +e₃₂` (DROP-FLAG §5 lines 371–372, DROP-B §4 line 315). -/
theorem perp_section_one_add_dot_pos {Ω_hat : Set (Fin 8 → E32)}
    {u : (Fin 8 → E32) → E32}
    (hunit : ∀ F ∈ Ω_hat, normSq33 (u F) = 1)
    (hperp : ∀ F ∈ Ω_hat, ∀ i : Fin 8, dot33 (u F) (F i) = 0)
    (hD : ∀ F ∈ Ω_hat, (∀ i : Fin 8, inPi31 (F i)) → u F = e32) :
    ∀ F ∈ Ω_hat, 0 < 1 + dot33 (u F) e32 := by
  intro F hF
  refine cauchy_schwarz33_unit (hunit F hF) normSq33_e32 ?_
  intro hneg
  have hpi : ∀ i : Fin 8, inPi31 (F i) := by
    intro i
    have hp := hperp F hF i
    rw [hneg] at hp
    have hneg_dot : dot33 (-e32) (F i) = -F i (Fin.last 32) := by
      have : -e32 = (-1 : ℝ) • e32 := by ext k; simp
      rw [this, dot33_smul_left, dot33_comm e32, dot33_e32_right]
      ring
    rw [hneg_dot] at hp
    unfold inPi31
    linarith only [hp]
  have hpos := hD F hF hpi
  have h1 : e32 (Fin.last 32) = 1 := by simp [e32, ebasis]
  have h2 := congrFun (hpos.symm.trans hneg) (Fin.last 32)
  simp only [Pi.neg_apply, h1] at h2
  linarith only [h2]

/-- DROP-FLAG §5, DROP-B §4 & DROP-UNION §3 (Shortest-rotation Stiefel & Grassmannian retraction):
Given any continuous unit perpendicular section `u : Ω_hat → Π₃₂` equal to `X³²` on the
degree-drop locus `D_hat = {F ∈ Ω_hat | ∀ i, F i ∈ Π₃₁}`, applying `rodriguez (u F) e₃₂`
yields a continuous map `Φ : Ω_hat → V₈(Π₃₁)` equal to the identity on `D_hat` (and in particular
on `sphereFrame P` for every `P ∈ DropSphere24` inside `Ω_hat`). -/
theorem shortest_rotation_stiefel_retraction {Ω_hat : Set (Fin 8 → E32)}
    (hΩ : ∀ F ∈ Ω_hat, IsFrame8 F)
    {u : (Fin 8 → E32) → E32}
    (hu_cont : ContinuousOn u Ω_hat)
    (hunit : ∀ F ∈ Ω_hat, normSq33 (u F) = 1)
    (hperp : ∀ F ∈ Ω_hat, ∀ i : Fin 8, dot33 (u F) (F i) = 0)
    (hD : ∀ F ∈ Ω_hat, (∀ i : Fin 8, inPi31 (F i)) → u F = e32) :
    let Φ : (Fin 8 → E32) → (Fin 8 → E32) := fun F i => rodriguez (u F) e32 (F i)
    ContinuousOn Φ Ω_hat ∧
      (∀ F ∈ Ω_hat, IsFrame8Pi31 (Φ F)) ∧
      (∀ F ∈ Ω_hat, (∀ i : Fin 8, inPi31 (F i)) → Φ F = F) := by
  intro Φ
  have hden_pos : ∀ F ∈ Ω_hat, 0 < 1 + dot33 (u F) e32 :=
    perp_section_one_add_dot_pos hunit hperp hD
  have hcont : ContinuousOn Φ Ω_hat := by
    rw [continuousOn_pi]
    intro i
    rw [continuousOn_pi]
    intro k
    have hFi : ContinuousOn (fun F : Fin 8 → E32 => F i) Ω_hat :=
      (continuous_apply i).continuousOn
    have hu_pe : ContinuousOn (fun F => u F + e32) Ω_hat :=
      hu_cont.add continuousOn_const
    have hdot_num : ContinuousOn (fun F => dot33 (u F + e32) (F i)) Ω_hat := by
      unfold dot33
      refine contOn_sum_finset Finset.univ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hu_pe).mul
        ((continuous_apply j).comp_continuousOn hFi)
    have hdot_den : ContinuousOn (fun F => 1 + dot33 (u F) e32) Ω_hat := by
      refine continuousOn_const.add ?_
      unfold dot33
      refine contOn_sum_finset Finset.univ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hu_cont).mul continuousOn_const
    have hdot_uF : ContinuousOn (fun F => dot33 (u F) (F i)) Ω_hat := by
      unfold dot33
      refine contOn_sum_finset Finset.univ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hu_cont).mul
        ((continuous_apply j).comp_continuousOn hFi)
    have hdiv : ContinuousOn (fun F => dot33 (u F + e32) (F i) / (1 + dot33 (u F) e32)) Ω_hat :=
      hdot_num.div hdot_den (fun F hF => (hden_pos F hF).ne')
    have hk_Fi := (continuous_apply k).comp_continuousOn hFi
    have hk_upe := (continuous_apply k).comp_continuousOn hu_pe
    exact (hk_Fi.sub (hdiv.mul hk_upe)).add ((continuousOn_const.mul hdot_uF).mul continuousOn_const)
  refine ⟨hcont, fun F hF => ?_, fun F hF hpi => ?_⟩
  · refine ⟨fun i j => ?_, fun i => ?_⟩
    · dsimp [Φ]
      rw [rodriguez_isometry (hunit F hF) normSq33_e32 (hden_pos F hF).ne']
      exact hΩ F hF i j
    · change rodriguez (u F) e32 (F i) (Fin.last 32) = 0
      rw [← dot33_e32_right (rodriguez (u F) e32 (F i)), dot33_comm]
      exact rodriguez_perp_to_target normSq33_e32 (hden_pos F hF).ne' (hperp F hF i)
  · funext i
    dsimp [Φ]
    rw [hD F hF hpi]
    exact rodriguez_self normSq33_e32 (F i)

/-- `33 × 33` orthogonal matrix of `rodriguez u e` in the standard monomial basis. -/
def rodriguezMat (u e : E32) : Mat33 :=
  fun r c => rodriguez u e (ebasis c) r

lemma rodriguez_eq_matVec33 (u e x : E32) :
    rodriguez u e x = matVec33 (rodriguezMat u e) x := by
  ext r
  unfold rodriguezMat matVec33 rodriguez
  have hx_upe : dot33 (u + e) x = ∑ c : Fin 33, (u c + e c) * x c := rfl
  have hx_u : dot33 u x = ∑ c : Fin 33, u c * x c := rfl
  have hxr : x r = ∑ c : Fin 33, ebasis c r * x c := by
    rw [Finset.sum_eq_single r]
    · simp [ebasis]
    · intro c _ hcr; simp [ebasis, Ne.symm hcr]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  have hterm1 : (∑ c : Fin 33, (u c + e c) * x c) * (1 + dot33 u e)⁻¹ * (u r + e r) =
      ∑ c : Fin 33, ((u c + e c) * x c) * (1 + dot33 u e)⁻¹ * (u r + e r) := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have hterm2 : 2 * (∑ c : Fin 33, u c * x c) * e r =
      ∑ c : Fin 33, (2 * (u c * x c)) * e r := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hx_upe, hx_u, hterm1, hterm2]
  nth_rw 1 [hxr]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [dot33_ebasis_right, dot33_ebasis_right]
  simp only [Pi.add_apply]
  ring

lemma projOfFrame_rodriguez (u e : E32) (F : Fin 8 → E32) :
    projOfFrame (fun i => rodriguez u e (F i)) =
      matMul33 (matMul33 (rodriguezMat u e) (projOfFrame F)) (matTr33 (rodriguezMat u e)) := by
  ext r c
  simp only [projOfFrame, rodriguez_eq_matVec33, matVec33, matMul33, matTr33]
  trans ∑ i : Fin 8, ∑ a : Fin 33, ∑ b : Fin 33,
      rodriguezMat u e r a * (F i a * F i b) * rodriguezMat u e c b
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  · rw [Finset.sum_comm]
    trans ∑ a : Fin 33, ∑ b : Fin 33,
        rodriguezMat u e r a * (∑ i : Fin 8, F i a * F i b) * rodriguezMat u e c b
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_mul]

/-- Unframed Grassmannian form of the shortest-rotation retraction (`Gr₈(Π₃₂) → Gr₈(Π₃₁)`):
given a continuous unit section `u : Ω → Π₃₂` on `Ω ⊆ Gr₈(Π₃₂)` such that `P u(P) = 0`
(i.e. `u(P) ∈ W⊥` for `P = P_W`) and `u(P) = X³²` on `D = Ω ∩ Gr₈(Π₃₁)`, conjugation by
`rodriguezMat (u P) e₃₂` defines a continuous map `Ω → Gr₈(Π₃₁)` fixing `D` pointwise. -/
theorem shortest_rotation_grassmann_retraction
    {Ω : Set Mat33} (hΩ : Ω ⊆ Gr8)
    {u : Mat33 → E32}
    (hu_cont : ContinuousOn u Ω)
    (hunit : ∀ P ∈ Ω, normSq33 (u P) = 1)
    (hperp : ∀ P ∈ Ω, matVec33 P (u P) = 0)
    (hD : ∀ P ∈ Ω, P ∈ Gr8Pi31 → u P = e32) :
    let Ψ : Mat33 → Mat33 :=
      fun P => matMul33 (matMul33 (rodriguezMat (u P) e32) P) (matTr33 (rodriguezMat (u P) e32))
    ContinuousOn Ψ Ω ∧
      (∀ P ∈ Ω, Ψ P ∈ Gr8Pi31) ∧
      (∀ P ∈ Ω, P ∈ Gr8Pi31 → Ψ P = P) := by
  intro Ψ
  have hperp_frame : ∀ P ∈ Ω, ∀ F : Fin 8 → E32, projOfFrame F = P →
      ∀ i : Fin 8, dot33 (u P) (F i) = 0 := by
    intro P hP F hFP i
    have hmul0 : dot33 (u P) (matVec33 P (u P)) = 0 := by rw [hperp P hP]; simp [dot33]
    have hmul : dot33 (u P) (matVec33 (projOfFrame F) (u P)) = 0 := by rwa [hFP]
    have hsum_sq : dot33 (u P) (matVec33 (projOfFrame F) (u P)) =
        ∑ j : Fin 8, dot33 (u P) (F j) ^ 2 := by
      unfold dot33 projOfFrame matVec33
      trans ∑ a : Fin 33, ∑ j : Fin 8, ∑ b : Fin 33, u P a * (F j a * F j b * u P b)
      · refine Finset.sum_congr rfl fun a _ => ?_
        dsimp
        trans u P a * ∑ j : Fin 8, ∑ b : Fin 33, F j a * F j b * u P b
        · congr 1
          trans ∑ b : Fin 33, ∑ j : Fin 8, F j a * F j b * u P b
          · refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]
          · rw [Finset.sum_comm]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sq]
        trans (∑ a : Fin 33, u P a * F j a) * (∑ b : Fin 33, u P b * F j b)
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        · rfl
    rw [hsum_sq] at hmul
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (dot33 (u P) (F j)))).mp hmul
    exact sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  have hden_pos : ∀ P ∈ Ω, 0 < 1 + dot33 (u P) e32 := by
    intro P hP
    obtain ⟨F, hF_fr, hFP⟩ := hΩ hP
    refine cauchy_schwarz33_unit (hunit P hP) normSq33_e32 ?_
    intro hneg
    have hpi : ∀ i : Fin 8, inPi31 (F i) := by
      intro i
      have hp := hperp_frame P hP F hFP i
      rw [hneg] at hp
      have hneg_dot : dot33 (-e32) (F i) = -F i (Fin.last 32) := by
        have : -e32 = (-1 : ℝ) • e32 := by ext k; simp
        rw [this, dot33_smul_left, dot33_comm e32, dot33_e32_right]
        ring
      rw [hneg_dot] at hp
      unfold inPi31; linarith only [hp]
    have hP_D : P ∈ Gr8Pi31 := ⟨F, ⟨hF_fr, hpi⟩, hFP⟩
    have hpos := hD P hP hP_D
    have h1 : e32 (Fin.last 32) = 1 := by simp [e32, ebasis]
    have h2 := congrFun (hpos.symm.trans hneg) (Fin.last 32)
    simp only [Pi.neg_apply, h1] at h2
    linarith only [h2]
  have hcont_M : ContinuousOn (fun P => rodriguezMat (u P) e32) Ω := by
    rw [continuousOn_pi]; intro r; rw [continuousOn_pi]; intro c
    unfold rodriguezMat rodriguez
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hu_pe : ContinuousOn (fun P => u P + e32) Ω := hu_cont.add continuousOn_const
    have hdot_num : ContinuousOn (fun P => dot33 (u P + e32) (ebasis c)) Ω := by
      unfold dot33
      refine contOn_sum_finset Finset.univ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hu_pe).mul continuousOn_const
    have hdot_den : ContinuousOn (fun P => 1 + dot33 (u P) e32) Ω := by
      refine continuousOn_const.add ?_
      unfold dot33
      refine contOn_sum_finset Finset.univ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hu_cont).mul continuousOn_const
    have hdot_ue : ContinuousOn (fun P => dot33 (u P) (ebasis c)) Ω := by
      unfold dot33
      refine contOn_sum_finset Finset.univ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hu_cont).mul continuousOn_const
    have hdiv := hdot_num.div hdot_den (fun P hP => (hden_pos P hP).ne')
    have hr_upe : ContinuousOn (fun P => u P r + e32 r) Ω :=
      ((continuous_apply r).comp_continuousOn hu_cont).add continuousOn_const
    exact (continuousOn_const.sub (hdiv.mul hr_upe)).add
      ((continuousOn_const.mul hdot_ue).mul continuousOn_const)
  have hcont_Ψ : ContinuousOn Ψ Ω := by
    rw [continuousOn_pi]; intro r; rw [continuousOn_pi]; intro c
    dsimp [Ψ, matMul33, matTr33]
    refine contOn_sum_finset Finset.univ fun b _ => ?_
    have hMc : ContinuousOn (fun P => rodriguezMat (u P) e32 c b) Ω :=
      (continuous_apply b).comp_continuousOn ((continuous_apply c).comp_continuousOn hcont_M)
    refine (contOn_sum_finset Finset.univ fun a _ => ?_).mul hMc
    have hMr : ContinuousOn (fun P => rodriguezMat (u P) e32 r a) Ω :=
      (continuous_apply a).comp_continuousOn ((continuous_apply r).comp_continuousOn hcont_M)
    have hPab : ContinuousOn (fun P : Mat33 => P a b) Ω :=
      (continuous_apply b).comp_continuousOn (continuous_apply a).continuousOn
    exact hMr.mul hPab
  refine ⟨hcont_Ψ, fun P hP => ?_, fun P hP hP_D => ?_⟩
  · obtain ⟨F, hF_fr, hFP⟩ := hΩ hP
    refine ⟨fun i => rodriguez (u P) e32 (F i), ⟨fun i j => ?_, fun i => ?_⟩, ?_⟩
    · rw [rodriguez_isometry (hunit P hP) normSq33_e32 (hden_pos P hP).ne']
      exact hF_fr i j
    · change rodriguez (u P) e32 (F i) (Fin.last 32) = 0
      rw [← dot33_e32_right (rodriguez (u P) e32 (F i)), dot33_comm]
      exact rodriguez_perp_to_target normSq33_e32 (hden_pos P hP).ne' (hperp_frame P hP F hFP i)
    · rw [projOfFrame_rodriguez, hFP]
  · have huP : u P = e32 := hD P hP hP_D
    obtain ⟨F, _, hFP⟩ := hP_D
    dsimp [Ψ]
    rw [huP, ← hFP, ← projOfFrame_rodriguez]
    congr 1; funext i
    exact rodriguez_self normSq33_e32 (F i)

end
end MultiplicationBudget.DropUnion
