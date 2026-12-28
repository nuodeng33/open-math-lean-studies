module

public import LogRank.SymmetricPrediction

/-! Only the evaluations with the opposite label have to be
separated. A different witness may be used at each anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {K L : Matrix X X ℝ} {s : X → ℝ} {x : X} {c d : ℝ}

def Separates (K : Matrix X X ℝ) (x : X) (s : X → ℝ) (c : ℝ) :=
  0 ≤ c ∧ K.PosSemidef ∧ ∀ u : X → ℝ, (∀ i, s i = s x → u i = 0) →
    (1+4*c) * (u ⬝ᵥ K.col x)^2 ≤ u ⬝ᵥ K *ᵥ u

def window (u : X → ℝ) (K : Matrix X X ℝ) (x : X) := fun i => u i * K i x

theorem joint_form {W : Matrix J X ℝ} (hw : repr L W) (K : Matrix X X ℝ)
    (u : X → ℝ) :
    u ⬝ᵥ (K.hadamard L) *ᵥ u =
      ∑ j, (fun i => u i * W j i) ⬝ᵥ K *ᵥ (fun i => u i * W j i) := by
  simp only [dotProduct,mulVec,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset J))]
  refine sum_congr rfl fun k _ => ?_
  rw [hadamard_apply,← rep_entry hw,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem Separates.joint (ha : Separates K x s c) (hl : L.PosSemidef)
    (u : X → ℝ) (hu : ∀ i, s i = s x → u i = 0) :
    (1+4*c) * (window u K x ⬝ᵥ L *ᵥ window u K x) ≤
    u ⬝ᵥ (K.hadamard L) *ᵥ u := by
  obtain ⟨W,hw⟩ := rep_pos hl
  have he : window u K x ⬝ᵥ L *ᵥ window u K x =
      ∑ j, ((fun i => u i * W j i) ⬝ᵥ K.col x)^2 := by
    let v := window u K x
    have hh (j) : (W *ᵥ v) j = (fun i => u i * W j i) ⬝ᵥ K.col x := by
      simp only [mulVec,dotProduct,v,window,col_apply]
      exact sum_congr rfl fun i _ => by ring
    change v ⬝ᵥ L *ᵥ v = _
    rw [← show Wᵀ*W=L from hw,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
      transpose_transpose,dotProduct]
    simp only [hh,sq]
  rw [joint_form hw,he,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  exact ha.2.2 _ fun i h => by rw [hu i h,zero_mul]

theorem Separates.product (ha : Separates K x s c) (hb : Separates L x s d)
    : Separates (K.hadamard L) x s (mix c d) := by
  have hc := ha.1
  have hd := hb.1
  refine ⟨by unfold mix; positivity,ha.2.1.hadamard hb.2.1,fun u hu => ?_⟩
  have he : u ⬝ᵥ (K.hadamard L).col x = window u K x ⬝ᵥ L.col x := by
    simp only [window,dotProduct,col_apply,hadamard_apply,mul_assoc]
  rw [mix_succ,he,mul_assoc]
  have hv := hb.2.2 (window u K x) (fun i h => by simp [window,hu i h])
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (ha.joint hb.2.1 u hu)

theorem Separates.join (ha : Separates (kernel a z) x s c)
    (hb : Separates (kernel b z) x s d) : Separates (kernel (a+b) z) x s (mix c d) := by
  have hh : (kernel a z).hadamard (kernel b z) = kernel (a+b) z := by
    ext i j
    exact g_add a b (z i) (z j)
  rw [← hh]
  exact ha.product hb

theorem Separates.baseline (h : K.PosSemidef) (hx : K x x = 1) (s : X → ℝ) :
    Separates K x s 0 := by
  classical
  refine ⟨le_rfl,h,fun u _ => ?_⟩
  have hh := form_cs h u (Pi.single x 1)
  simpa only [mulVec_single_one,single_dotProduct,col_apply,hx,one_mul,mul_one,
    mul_zero,add_zero] using hh

theorem Separates.times (h : Separates (kernel a z) x s c) (n : ℕ) :
    Separates (kernel (n*a) z) x s (repeated n c) := by
  induction n with
  | zero =>
    rw [show repeated 0 c = 0 by simp [repeated],Nat.cast_zero,zero_mul]
    exact baseline (kernel_pos le_rfl z) (g_diag _ _) _
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,
      show repeated (n+1) c = mix (repeated n c) c by rw [repeated,repeated,mix,pow_succ];ring]
    exact ih.join h

end LogRank.Angle
