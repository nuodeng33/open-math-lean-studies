module

public import LogRank.BeaconLift
public import LogRank.Ferry

/-! Eligibility cuts the trace in half. At the last cut every surviving column has a zero readout. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Beacon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Compression
variable {X Y Z I : Type} {H j k u d m q r : ℕ} {n a b t : ℝ}
variable [Fintype I] {A D : Matrix I I ℝ}

variable [Fintype X] {G : X → Matrix I I ℝ} {F : Matrix X I ℝ}
  {V : Y → I → ℝ} {S : Finset Y}

def live (G : X → Matrix I I ℝ) (n : ℝ) (j : ℕ) (D : Matrix I I ℝ) :=
  univ.filter fun i => Angle.short D ∧ (Dᵀ * G i * D).trace ≤ cap n j

theorem live_zero (h : ∀ i, (G i).trace ≤ n^6) : live G n 0 1 = univ := by
  have hh : Angle.short (1 : Matrix I I ℝ) := by intro u; rw [one_mulVec]
  ext i
  simp [live,cap,hh,h]

theorem finish (hn : Size H n) (hg : ∀ i, (G i).PosSemidef)
    (hf : ∀ i v, (F i ⬝ᵥ v)^2 ≤ v ⬝ᵥ G i *ᵥ v)
    (hr : Reaches V n (10*H) D S)
    {i : X} (hi : i ∈ live G n (10*H) D) {y : Y} (hy : y ∈ S) :
    (F i ⬝ᵥ V y)^2 < 1 := by
  obtain ⟨u,hu,he⟩ := hr y hy
  have ht : en u ≤ n^2 := by
    refine he.trans (pow_le_pow_left₀ ?_ ?_ _)
    · have := hn.pos; positivity
    push_cast
    linarith only [hn.room.2]
  have hd := (mem_filter.mp hi).2.2
  rw [← hu]
  apply lt_of_le_of_lt (hf _ _)
  rw [← transport_form]
  exact ((quad (psd (hg i) D) u).1.trans
    (mul_le_mul hd ht (en_nn _) (hn.still le_rfl).1.le)).trans_lt hn.read

theorem budget (hn : Size H n) (hj : j < 10*H)
    (hi : (Fintype.card I:ℝ) ≤ n)
    (hh : (A.trace:ℝ) ≤ Fintype.card I * tol n) :
    A.trace ≤ cap n j/32 := by
  apply hh.trans
  exact (mul_le_mul_of_nonneg_right hi (by unfold tol; positivity)).trans
    (hn.still hj.le).2.1

end LogRank.Beacon
