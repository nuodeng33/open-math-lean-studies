module

public import StructureCompetition.IsolatedGaps.Adjoin

/-! Adjoining a twelve shifts all logarithmic drops by the same fixed vector. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

variable {P : Prefix} {B S : Reg} {p q Y Z : ℝ[X]} {h : ℕ}

lemma log_short (hh : 2 ≤ h) (hp : p.natDegree ≤ 4*h-8) (Y : ℝ[X]) :
    logDrops (4*h) (Y+p) = logDrops (4*h) Y := by
  have he : Y+p-Y ∈ alignedRows (h-1) 0 := by
    rw [add_sub_cancel_left]
    exact low_aligned (by omega)
  have hz := logDrops_eq (by omega : 0 < h-1) he
  rwa [show 4*(h-1)+4 = 4*h by omega] at hz

lemma log_twelve (hq : q ∈ P.U) :
    logDrops 12 (P.T+q) = logDrops 12 P.T := by
  have he : P.T+q-P.T ∈ alignedRows 2 0 := by
    rw [add_sub_cancel_left]
    exact P.head_aligned hq
  exact logDrops_eq (by decide) he

theorem Form.drops (hf : Form P B Y Z) (r : Base P B h) (hy : MonicBlock h Y) :
    MonicBlock (h+3) Z ∧
      logDrops (4*(h+3)) Z = logDrops (4*h) Y + logDrops 12 P.T := by
  obtain ⟨u,hu,v,hv,w,hw,rfl⟩ := hf
  have hh := r.steps
  have hb := r.bound _ hw
  have hp := r.block hy hu
  have hq := add_block P.topBlock (P.head_aligned hv) (by decide)
  refine ⟨add_short (r.paired hy hu hv) (by omega),?_⟩
  rw [log_short (by omega : 2 ≤ h+3) (by omega : w.natDegree ≤ 4*(h+3)-8),
    Nat.mul_add,logDrops_mul (by omega) (by decide) hp hq,log_short (by omega) (r.bound _ hu),
    show 4*3=12 by decide,log_twelve hv]

theorem gate_drops (r : Base P B h) (hy : MonicBlock h Y) (hs : Program (augment B Y) 1 S)
    (hz : Z ∈ S) (hd : Z.natDegree = 4*(h+3)) (ht : Z.coeff (4*(h+3)) = 1) :
    S = augment (augment B Y) Z ∧ MonicBlock (h+3) Z ∧
      logDrops (4*(h+3)) Z = logDrops (4*h) Y + logDrops 12 P.T := by
  obtain ⟨hf,he⟩ := r.extension hy hs hz hd ht
  exact ⟨he,hf.drops r hy⟩

lemma Head.log {l : Level} {z β g : ℝ} (hy : Head l Y z β g) :
    logDrops l.degree Y = (z,β,g-z*β) := (read_log ..).mpr hy.2

lemma from_log {l : Level} {z β γ : ℝ} (hy : MonicBlock l.height Y)
    (he : logDrops l.degree Y = (z,β,γ)) : Head l Y z β (γ+z*β) := by
  refine ⟨hy,(read_log ..).mp ?_⟩
  rwa [add_sub_cancel_right]

theorem promote {l m : Level} {z β g : ℝ} (hm : m.height = l.height+3)
    (r : Base P B l.height) (hy : Head l Y z β g) (hs : Program (augment B Y) 1 S)
    (hz : Z ∈ S) (hd : Z.natDegree = m.degree) (ht : Z.coeff m.degree = 1) :
    S = augment (augment B Y) Z ∧
    Head m Z (z+(P.h6+P.d)) (β+(P.h5+P.e))
      (g-z*β+(P.h3-P.h6*P.h5-P.d*P.e)+(z+(P.h6+P.d))*(β+(P.h5+P.e))) := by
  have he : m.degree = 4*(l.height+3) := by rw [Level.degree,hm]
  rw [he] at hd ht
  obtain ⟨ha,hb,hc⟩ := gate_drops r hy.1 hs hz hd ht
  refine ⟨ha,from_log (by rw [hm];exact hb) ?_⟩
  rw [he,hc,← show l.degree = 4*l.height by rfl,hy.log,top_log]
  rfl

end

end StructureCompetition.IsolatedGaps
