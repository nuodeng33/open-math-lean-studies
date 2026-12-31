import CycPair
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Actual quotient of the integer zero-sum rows by all pair-and-singleton descents. -/
namespace CycQuot
open CycGauge CycLevels CycPair

variable {N : ℕ} [NeZero N] {R : Type*} [AddCommGroup R]

def rows (N : ℕ) [NeZero N] : AddSubgroup (Row N) where
  carrier := {a | mass a = 0}
  zero_mem' := by simp [mass]
  add_mem' := by
    intro a b ha hb
    change mass a = 0 at ha
    change mass b = 0 at hb
    change mass (a+b) = 0
    simpa only [mass,Pi.add_apply,Finset.sum_add_distrib] using
      (show mass a + mass b = 0 by rw [ha,hb,add_zero])
  neg_mem' := by
    intro a ha
    change mass a = 0 at ha
    change mass (-a) = 0
    simpa only [mass,Pi.neg_apply,Finset.sum_neg_distrib] using
      (show -mass a = 0 by rw [ha,neg_zero])

theorem codeAdd (a b : Row N) : code (a+b) = code a + code b := by
  have h := codeSub (a+b) b
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

def readCode (N : ℕ) [NeZero N] : rows N →+ ZMod N :=
  AddMonoidHom.mk' (fun a => code a.val) (fun a b => codeAdd a.val b.val)

theorem onto (N : ℕ) [NeZero N] : Function.Surjective (readCode N) := by
  intro z
  obtain ⟨a,ha,hz⟩ := every z
  exact ⟨⟨a,ha⟩,hz⟩

def descended (S : Surface N R) : AddSubgroup (rows N) where
  carrier := {a | ∃ x, S.admissible x ∧ S.read (x 0) = a.val}
  zero_mem' := by
    refine ⟨fun _ => 0,⟨by simp,by simp⟩,?_⟩
    exact S.read.map_zero
  add_mem' := by
    rintro a b ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    refine ⟨fun i => x i+y i, ⟨?_,?_⟩,?_⟩
    · rw [Finset.sum_add_distrib,hx.1,hy.1,add_zero]
    · intro i j
      simp only [map_add,hx.2 i j,hy.2 i j]
    · exact (map_add S.read (x 0) (y 0)).trans (congrArg₂ (· + ·) ex ey)
  neg_mem' := by
    rintro a ⟨x,hx,ex⟩
    refine ⟨fun i => -x i,⟨?_,?_⟩,?_⟩
    · rw [Finset.sum_neg_distrib,hx.1,neg_zero]
    · intro i j
      simp only [map_neg,hx.2 i j]
    · exact (map_neg S.read (x 0)).trans (congrArg Neg.neg ex)

theorem kernel (S : Surface N R) : descended S = (readCode N).ker := by
  ext a
  rw [AddMonoidHom.mem_ker]
  change (∃ x, S.admissible x ∧ S.read (x 0) = a.val) ↔ code a.val = 0
  rw [S.all,test (show mass a.val = 0 from a.property)]

noncomputable def exactGroup (S : Surface N R) : (rows N ⧸ descended S) ≃+ ZMod N := by
  rw [kernel S]
  exact QuotientAddGroup.quotientKerEquivOfSurjective (readCode N) (onto N)

theorem identified (S : Surface N R) :
    Nonempty ((rows N ⧸ descended S) ≃+ ZMod N) := ⟨exactGroup S⟩

end CycQuot
