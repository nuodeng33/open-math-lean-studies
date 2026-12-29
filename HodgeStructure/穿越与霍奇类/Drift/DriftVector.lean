import DriftEigen
noncomputable section
namespace MovingPole
open Matrix
variable {A : Type*} [CommRing A]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Matrix ι ι A} {v : ι → A} {i : ι}

def Parallel (M : Matrix ι ι A) (v : ι → A) (i : ι) : Prop :=
  (M *ᵥ v) i • v = v i • M *ᵥ v

theorem shiftVector (h : Parallel M v i) (a : A) : Parallel (M-a • 1) v i := by
  unfold Parallel at *
  rw [sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,
    sub_smul,h,smul_sub,smul_eq_mul,mul_smul,smul_comm a]

theorem vectorPower (h : Parallel M v i) (n : ℕ) :
    (M *ᵥ v) i ^ n • v = v i ^ n • (M^n *ᵥ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change (M *ᵥ v) i • v = v i • M *ᵥ v at h
    rw [pow_succ,mul_smul,h,smul_comm,← mulVec_smul,ih,mulVec_smul,mulVec_mulVec,
      ← mul_smul,← pow_succ',← pow_succ']

theorem columnPower (h : Parallel M v i) (n : ℕ) :
    v i ^ n ∣ (M *ᵥ v) i ^ (n+1) := by
  have hh := congrArg (fun w => (M *ᵥ w) i) (vectorPower h n)
  simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul] at hh
  exact ⟨_,(pow_succ _ _).trans hh⟩

theorem shiftedColumn (h : Parallel M v i) (a : A) (n : ℕ) :
    v i ^ n ∣ ((M *ᵥ v) i-v i*a) ^ (n+1) := by
  have hh := columnPower (shiftVector h a) n
  rwa [sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,mul_comm a] at hh

end MovingPole
