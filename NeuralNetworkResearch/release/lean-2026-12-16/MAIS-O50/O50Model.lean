import O50Flow
import Mathlib.Tactic

/-! # MAIS-O50: privileged-basis sign event and physical decoder bounds
The two bias blocks are trainable; they vanish only at initialization. -/

open Set Filter Topology MeasureTheory
namespace O50
noncomputable section

abbrev Idx (m k : ℕ) :=
  ((Fin k × Fin m) ⊕ Fin k) ⊕ ((Fin m × Fin k) ⊕ Fin m)
abbrev Param (m k : ℕ) := EuclideanSpace ℝ (Idx m k)

variable {m k : ℕ}

def W (p : Param m k) (j : Fin k) (i : Fin m) : ℝ := p (.inl (.inl (j,i)))
def V (p : Param m k) (i : Fin m) (j : Fin k) : ℝ := p (.inr (.inl (i,j)))
def b (p : Param m k) (j : Fin k) : ℝ := p (.inl (.inr j))
def c (p : Param m k) (i : Fin m) : ℝ := p (.inr (.inr i))

def hidden (p : Param m k) (x : Fin m → ℝ) (j : Fin k) :=
  max ((∑ i, W p j i * x i) + b p j) 0

def decoder (p : Param m k) (x : Fin m → ℝ) (i : Fin m) :=
  (∑ j, V p i j * hidden p x j) + c p i

def out (p : Param m k) (x : Fin m → ℝ) (i : Fin m) := max (decoder p x i) 0

def cost (p : Param m k) (x : Fin m → ℝ) :=
  ∑ i, (x i - out p x i)^2

def Signs (p : Param m k) :=
  (∀ i j, V p i j < 0) ∧ ∃ j, ∀ i, 0 < W p j i

def Initial (p : Param m k) := Signs p ∧ (∀ j, b p j = 0) ∧ (∀ i, c p i = 0)

def Cube (x : Fin m → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1

theorem margin [NeZero m] {p : Param m k} (hp : Initial p) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (x : Fin m → ℝ), Cube x →
      ∀ i, decoder p x i ≤ -κ * ∑ l, x l := by
  obtain ⟨⟨hv,j,hw⟩,hb,hc⟩ := hp
  let f (a : Fin m × Fin m) := -(V p a.1 j) * W p j a.2
  obtain ⟨a,_,hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨f a, mul_pos (neg_pos.mpr (hv _ _)) (hw _), ?_⟩
  intro x hx i
  rw [decoder,hc i,add_zero]
  calc
    _ ≤ V p i j * hidden p x j := by
      rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib]
      exact Finset.single_le_sum
        (f:=fun l => -(V p i l * hidden p x l)) (fun l _ => neg_nonneg.mpr
          (mul_nonpos_of_nonpos_of_nonneg (hv i l).le (le_max_right _ _))) (Finset.mem_univ j)
    _ ≤ V p i j * (∑ l, W p j l * x l) := by
      apply mul_le_mul_of_nonpos_left _ (hv i j).le
      rw [hidden, hb j, add_zero]
      exact le_max_left _ _
    _ ≤ _ := by
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (hx l).1
      have hh : f a ≤ -V p i j * W p j l := hmin (i,l) (Finset.mem_univ _)
      linarith

private theorem coord (p : Param m k) (i : Idx m k) : |p i| ≤ ‖p‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p i

private theorem diff (p q : Param m k) (i : Idx m k) :
    |p i - q i| ≤ ‖p-q‖ := coord (p-q) i

private theorem abs_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ Fintype.card ι * B := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)

private theorem hidden_est (p q : Param m k) {x : Fin m → ℝ} (hx : Cube x) (j : Fin k) :
    |hidden p x j - hidden q x j| ≤ (m+1:ℝ) * ‖p-q‖ := by
  unfold hidden
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ (diff p q _)
  have h (i : Fin m) : |W p j i * x i - W q j i * x i| ≤ ‖p-q‖ := by
    rw [← sub_mul, abs_mul]
    simpa using mul_le_mul (show |W p j i - W q j i| ≤ ‖p-q‖ from diff p q _)
      ((abs_of_nonneg (hx i).1).trans_le (hx i).2) (abs_nonneg _) (norm_nonneg _)
  simpa using abs_sum _ h

private theorem hidden_bound (p : Param m k) {x : Fin m → ℝ} (hx : Cube x) (j : Fin k) :
    |hidden p x j| ≤ (m+1:ℝ) * ‖p‖ := by
  have hz : hidden (0 : Param m k) x j = 0 := by simp [hidden, W, b]
  simpa only [hz, sub_zero] using hidden_est p 0 hx j

def K (p : Param m k) := k * (2 * (m+1:ℝ) * (‖p‖+1)) + 1

theorem Kpos (p : Param m k) : 0 < K p := by unfold K; positivity

theorem decoder_lip {p y z : Param m k} (hy : ‖y-p‖ < 1) (hz : ‖z-p‖ < 1)
    {x : Fin m → ℝ} (hx : Cube x) (i : Fin m) :
    |decoder y x i - decoder z x i| ≤ K p * ‖y-z‖ := by
  have h1 : ‖y‖ ≤ ‖p‖ + 1 := by linarith [norm_sub_norm_le y p]
  have h2 : ‖z‖ ≤ ‖p‖ + 1 := by linarith [norm_sub_norm_le z p]
  have hj (j : Fin k) : |V y i j * hidden y x j - V z i j * hidden z x j| ≤
      2 * (m+1:ℝ) * (‖p‖+1) * ‖y-z‖ := by
    rw [show V y i j * hidden y x j - V z i j * hidden z x j =
      V y i j * (hidden y x j-hidden z x j) + (V y i j-V z i j)*hidden z x j by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hV : |V y i j| ≤ ‖p‖ + 1 := (coord y _).trans h1
    have hV' : |V y i j - V z i j| ≤ ‖y-z‖ := diff y z _
    have hg := (hidden_bound z hx j).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    exact (add_le_add (mul_le_mul hV (hidden_est y z hx j) (abs_nonneg _) (by positivity))
      (mul_le_mul hV' hg (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)
  rw [decoder, decoder, add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [K, add_mul, one_mul]
  refine add_le_add ?_ (diff y z _)
  simpa only [Fintype.card_fin, mul_assoc] using abs_sum _ hj

end
end O50

#print axioms O50.margin
#print axioms O50.decoder_lip
