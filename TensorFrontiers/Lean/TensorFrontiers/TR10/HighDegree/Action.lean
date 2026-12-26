module

public import TensorFrontiers.TR10.HighDegree.Frozen

/-! Coordinate operators from one-slot variations of a convergent frame. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem mv_lim {B : ℕ → Sq r} {A : Sq r} {v : ℕ → Space r} {w : Space r}
    (hB : Tendsto B atTop (𝓝 A)) (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun t => B t *ᵥ v t) atTop (𝓝 (A *ᵥ w)) := by
  have hc : Continuous (fun z : Sq r × Space r => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  exact (hc.tendsto _).comp (hB.prodMk_nhds hv)

theorem inv_lim {B : ℕ → Sq r} {A : Sq r} (hB : Tendsto B atTop (𝓝 A))
    (hA : A.det ≠ 0) : Tendsto (fun s => (B s)⁻¹) atTop (𝓝 A⁻¹) := by
  have h : ContinuousAt Ring.inverse A.det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv by funext z; exact Ring.inverse_eq_inv z]
    exact tendsto_id.inv₀ hA
  exact (continuousAt_matrix_inv A h).tendsto.comp hB

theorem det_lim {B : ℕ → Sq r} {A : Sq r} (hB : Tendsto B atTop (𝓝 A)) :
    Tendsto (fun s => (B s).det) atTop (𝓝 A.det) :=
  (continuous_id.matrix_det.tendsto _).comp hB

theorem block_mul {ι : Type} (g : ι → Space r) (c : Fin r → ι) (B : Sq r) :
    block (fun z => B *ᵥ g z) c = B * block g c := by
  ext i j
  rfl

theorem block_lim {ι : Type} {g : ℕ → ι → Space r} {f : ι → Space r}
    (c : Fin r → ι) (hg : ∀ z, Tendsto (fun s => g s z) atTop (𝓝 (f z))) :
    Tendsto (fun s => block (g s) c) atTop (𝓝 (block f c)) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (hg (c j)) i

def frozen (m : Family d n r) (i : Fin d) (b : Space n) (y : Config d n) : Space r :=
  m (Function.update y i b)

def Spanning (m : Family d n r) (i : Fin d) (b : Space n) : Prop :=
  Submodule.span ℂ (Set.range (frozen m i b)) = ⊤

theorem spanning_of_image {m : Family d n r} {i : Fin d} {x : Config d n}
    {I : Finset (Fin d)} (hi : i ∉ I) (h : image m x I = ⊤) :
    Spanning m i (x i) := by
  apply image_induction h
  intro y hy
  refine Submodule.subset_span ⟨y, ?_⟩
  rw [frozen, ← hy i hi, Function.update_eq_self]

namespace Frame

variable {T : Tensor d n} (F : Frame T r)

def ratio (s : ℕ) (i : Fin d) (b x : Space n) : Space r :=
  fun j => (F.A s j i ⬝ᵥ x) / (F.A s j i ⬝ᵥ b)

def raw (s : ℕ) (i : Fin d) (b x : Space n) : Sq r :=
  (F.B s)⁻¹ * diagonal (F.ratio s i b x) * F.B s

theorem seq_original (s : ℕ) (x : Config d n) :
    F.B s *ᵥ F.seq s x = packet (columns (F.A s)) x := by
  rw [F.seq_eq, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.regular s)),
    one_mulVec]

theorem nonzero_slot (s : ℕ) (i : Fin d) (b : Space n) (c : Fin r → Config d n)
    (h : (block (frozen (F.seq s) i b) c).det ≠ 0) (j : Fin r) :
    F.A s j i ⬝ᵥ b ≠ 0 := by
  let X := F.B s * block (frozen (F.seq s) i b) c
  have hd : X.det ≠ 0 := by
    rw [show X = _ from rfl, det_mul]
    exact mul_ne_zero (F.regular s) h
  intro he
  have hz : ∀ l, X j l = 0 := by
    intro l
    change (F.B s *ᵥ F.seq s (Function.update (c l) i b)) j = 0
    rw [F.seq_original, columns_apply]
    exact Finset.prod_eq_zero (mem_univ i) (by rw [Function.update_self, he])
  exact hd (Matrix.det_eq_zero_of_row_eq_zero j hz)

theorem raw_step (s : ℕ) (i : Fin d) (b x : Space n)
    (h : ∀ j, F.A s j i ⬝ᵥ b ≠ 0) (w : Config d n) :
    frozen (F.seq s) i x w = F.raw s i b x *ᵥ frozen (F.seq s) i b w := by
  rw [frozen, frozen, raw, ← mulVec_mulVec, F.seq_original, ← mulVec_mulVec, F.seq_eq]
  congr 1
  funext j
  rw [mulVec_diagonal, columns_apply, columns_apply, ratio]
  rw [← Finset.mul_prod_erase _ (fun l => F.A s j l ⬝ᵥ Function.update w i x l) (mem_univ i),
    ← Finset.mul_prod_erase _ (fun l => F.A s j l ⬝ᵥ Function.update w i b l) (mem_univ i)]
  have hp : (∏ l ∈ univ.erase i, F.A s j l ⬝ᵥ Function.update w i x l) =
      ∏ l ∈ univ.erase i, F.A s j l ⬝ᵥ Function.update w i b l := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (mem_erase.mp hl).1, Function.update_of_ne (mem_erase.mp hl).1]
  rw [Function.update_self, Function.update_self, hp, ← mul_assoc, div_mul_cancel₀ _ (h j)]

theorem raw_comm (s : ℕ) (i j : Fin d) (a b x y : Space n) :
    Commute (F.raw s i a x) (F.raw s j b y) := by
  have h := Matrix.mul_nonsing_inv (F.B s) (isUnit_iff_ne_zero.mpr (F.regular s))
  have hh (u v : Space r) :
      ((F.B s)⁻¹ * diagonal u * F.B s) * ((F.B s)⁻¹ * diagonal v * F.B s) =
      (F.B s)⁻¹ * diagonal (fun t => u t * v t) * F.B s := by
    rw [← diagonal_mul_diagonal, Matrix.mul_assoc ((F.B s)⁻¹ * _),
      ← Matrix.mul_assoc (F.B s), ← Matrix.mul_assoc (F.B s), h,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (F.B s)⁻¹]
  show F.raw s i a x * F.raw s j b y = F.raw s j b y * F.raw s i a x
  simp only [raw, hh, mul_comm (F.ratio s i a x _) (F.ratio s j b y _)]

end Frame

end TensorFrontiers.TR10.HighDegree
