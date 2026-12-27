module

public import RA18.MixEscape
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! The relative mixture game on a compact probability simplex. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder Filter Topology
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ} {i : Fin n} {F : Table n r}


variable {p : Choice n r → ℝ} {t : ℝ}

def succeeds (V : Frame n r) (t : ℝ) (a : Choice n r → Fin n → ℝ)
    (p : Choice n r → ℝ) : Prop :=
  ∀ i : Fin n, t * (∑ J, p J * mass (a J) i) ≤ ∑ J, p J * output V (a J)

def Prob (p : Choice n r → ℝ) := (∀ J, 0 ≤ p J) ∧ ∑ J, p J = 1

def winning (V : Frame n r) (t : ℝ) (F : Table n r) : Set (Choice n r → ℝ) :=
  {p | Prob p ∧ succeeds V t F.f p}

theorem by_weight {p : Choice n r → ℝ} (h : p ∈ winning V t F) : Works V t F p :=
  ⟨h.1.1,by rw [h.1.2];exact one_pos,h.2⟩

theorem normalize_work (h : Works V t F p) :
    (∑ J, p J)⁻¹ • p ∈ winning V t F := by
  let a := (∑ J, p J)⁻¹
  have hp : 0 < a := inv_pos.mpr h.2.1
  refine ⟨⟨fun J => mul_nonneg hp.le (h.1 J),?_⟩,fun i => ?_⟩
  · simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ h.2.1.ne']
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.2.2 i) hp.le

theorem able (h : Reaches V F t) (ht : 0 < t) : (winning V t F).Nonempty := by
  obtain ⟨T,q,_,hp,hb,he⟩ := h
  let p (J) := if J ∈ T then q J * sq (F.f J) else 0
  have hz (J) : 0 ≤ p J := by
    dsimp [p]
    split
    · exact mul_nonneg (hp J ‹_›).le (sq_nonnegative _)
    exact le_rfl
  have he' : Pay V F p = t := by
    rw [← he]
    unfold Pay p
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    refine sum_congr rfl fun J _ => ?_
    rw [output,energy]
    field_simp [(pos_sq (F.nz J)).ne']
  have hh (i) : Loads F p i ≤ 1 := by
    unfold Loads p
    simp only [ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]
    refine le_trans (le_of_eq ?_) (hb i)
    refine sum_congr rfl fun J _ => ?_
    rw [mass]
    field_simp [(pos_sq (F.nz J)).ne']
  have hn : 0 < ∑ J, p J := by
    by_contra! hs
    have h0 (J) : p J = 0 := le_antisymm ((single_le_sum
      (fun S (_ : S ∈ univ) => hz S) (mem_univ J)).trans hs) (hz J)
    have hv : Pay V F p = 0 := sum_eq_zero fun J _ => by rw [h0,zero_mul]
    exact ht.ne (hv.symm.trans he')
  refine ⟨_,normalize_work (p := p) (V := V) (t := t) (F := F) ⟨hz,hn,fun i => ?_⟩⟩
  rw [he']
  exact mul_le_of_le_one_right ht.le (hh i)

end RA18.Weight.Mixture
