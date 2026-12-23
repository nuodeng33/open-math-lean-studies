module

public import StructureCompetition.BinaryForms.WindowPlane

/-! Central differences with unit sup-norm bound, paired in each chosen direction. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {E : Type*} [AddCommGroup E]
variable {u : E} {f g : E → ℝ}

def centered (v : E) (f : E → ℝ) (x : E) := (f (x+v)-f (x-v))/2

def paired : List E → (E → ℝ) → E → ℝ
  | [] => id
  | v::V => fun f => centered v (centered v (paired V f))

theorem paired_sub (V : List E) (f g : E → ℝ) (x : E) :
    paired V (fun z => f z-g z) x=paired V f x-paired V g x := by
  induction V generalizing x with
  | nil => rfl
  | cons v V ih =>
    simp only [paired,centered,ih]
    ring

theorem paired_scale (V : List E) (a : ℝ) (f : E → ℝ) (x : E) :
    paired V (fun z => a*f z) x=a*paired V f x := by
  induction V generalizing x with
  | nil => rfl
  | cons v V ih =>
    simp only [paired,centered,ih]
    ring

theorem paired_finset {ι : Type*} (V : List E) (f : ι → E → ℝ) (S : Finset ι) (x : E) :
    paired V (fun z => ∑ i∈S, f i z) x=∑ i∈S, paired V (f i) x := by
  induction V generalizing x with
  | nil => rfl
  | cons v V ih =>
    simp only [paired,centered,ih,Finset.sum_sub_distrib,←Finset.sum_div]

theorem centered_le {M : ℝ} {x : E} (hp : |f (x+u)|≤M) (hn : |f (x-u)|≤M) :
    |centered u f x|≤M := by
  rw [centered,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_sub _ _).trans (by linarith only [hp,hn])

theorem paired_le {F : Type*} [NormedAddCommGroup F] {M ε : ℝ} (V : List F) (f : F → ℝ)
    (x : F) (hv : ∀ v∈V, ‖v‖≤ε)
    (hf : ∀ y, ‖y-x‖≤2*V.length*ε → |f y|≤M) :
    |paired V f x|≤M := by
  induction V generalizing x with
  | nil => exact hf x (by simp)
  | cons v V ih =>
    have hp := hv v List.mem_cons_self
    have hm : ∀ z, ‖z-x‖≤2*ε → |paired V f z|≤M := by
      intro z hz
      apply ih z (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      intro y hy
      apply hf
      have he := norm_sub_le_norm_sub_add_norm_sub y z x
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [hz,hy,he]
    rw [paired]
    apply centered_le <;> apply centered_le <;> apply hm
    · rw [show x+v+v-x=v+v by abel]
      linarith only [norm_add_le v v,hp]
    · rw [add_sub_cancel_right,sub_self,norm_zero]
      linarith only [hp,norm_nonneg v]
    · rw [sub_add_cancel,sub_self,norm_zero]
      linarith only [hp,norm_nonneg v]
    rw [show x-v-v-x= -(v+v) by abel,norm_neg]
    linarith only [norm_add_le v v,hp]

end
end StructureCompetition.BinaryForms
