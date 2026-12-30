module

public import LogRank.PhotonProtocol
public import LogRank.MailBookCover
public import LogRank.ShellUpper

/-! Each strategy fixes all the real linear maps. A row chooses the two vectors, subject to a unit bound on actual responses. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

structure Device (Y : Type) (a b : ℝ) where
  n : ℕ
  m : ℕ
  pos : 1 ≤ m
  width : (m : ℝ) + n ≤ b
  maps : Y → Matrix (Fin m) (Fin n) ℝ
  cost : ∀ y v, (maps y *ᵥ v) ⬝ᵥ (maps y *ᵥ v) ≤ a * (v ⬝ᵥ v)

def profiles (h : Device Y a b) : Set (Y → ℝ) :=
  {g | ∃ (z : Fin h.n → ℝ) (u : Fin h.m → ℝ), z ⬝ᵥ z ≤ 1 ∧ u ⬝ᵥ u = 1 ∧
    (∀ y, (h.maps y *ᵥ z) ⬝ᵥ (h.maps y *ᵥ z) ≤ 1) ∧
    ∀ y, g y = (1 - u ⬝ᵥ (h.maps y *ᵥ z))/2}

theorem midpoint (h : Device Y a b) : (fun _ => (1:ℝ)/2) ∈ profiles h := by
  refine ⟨0,Pi.single (⟨0,h.pos⟩ : Fin h.m) 1,?_⟩
  simp

theorem profile_mem (h : Device Y a b) (f : X → Y → Bool)
    (z : X → Fin h.n → ℝ) (u : X → Fin h.m → ℝ)
    (hr : Halo.Reads f z u h.maps a) (i : X) : (bitMatrix f).row i ∈ profiles h := by
  refine ⟨z i,u i,hr.input i,hr.output i,?_,?_⟩
  · intro y
    rw [hr.read,smul_dotProduct,dotProduct_smul,hr.output,smul_eq_mul,smul_eq_mul,
      mul_one,← sq,Angle.sign_square]
  intro y
  rw [hr.read,dotProduct_smul,hr.output,smul_eq_mul,mul_one]
  cases he : f i y <;> norm_num [Matrix.row_apply,bitMatrix_apply,Paths.signed,he]

theorem individual (ha : 1 ≤ a) (hb : 2 ≤ b) (f : X → Y → Bool) (i : X) :
    ∃ h : Device Y a b, (bitMatrix f).row i ∈ profiles h := by
  let T (y : Y) : Matrix (Fin 1) (Fin 1) ℝ :=
    Matrix.of fun _ _ => Paths.signed f i y
  have hc (y : Y) (v : Fin 1 → ℝ) :
      (T y *ᵥ v) ⬝ᵥ (T y *ᵥ v) ≤ a * (v ⬝ᵥ v) := by
    apply le_trans _ (le_mul_of_one_le_left (Angle.nn v) ha)
    simp only [T,mulVec,dotProduct,Fin.sum_univ_one,Matrix.of_apply]
    rw [mul_mul_mul_comm,← sq,Angle.sign_square,one_mul]
  let h : Device Y a b := ⟨1,1,le_rfl,by norm_num; linarith,T,hc⟩
  refine ⟨h,fun _ => 1,fun _ => 1,by simp [h,dotProduct],by simp [h,dotProduct],?_,?_⟩
  · intro y
    simp [h,T,mulVec,dotProduct,← sq,Angle.sign_square]
  intro y
  cases he : f i y <;> norm_num [h,T,Matrix.row_apply,bitMatrix_apply,Paths.signed,
    he,mulVec,dotProduct]

theorem pool (Y : Type) (ha : 1 ≤ a) (hb : 2 ≤ b) : Nonempty (Device Y a b) := by
  obtain ⟨h,_⟩ := individual ha hb (fun (_ : Unit) (_ : Y) => false) ()
  exact ⟨h⟩

variable [Fintype X] [Nonempty X] [Fintype Y]

theorem adaptive (f : X → Y → Bool) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    W_inf (profiles (Y := Y) (a := a) (b := b)) (Mail.rows f) = 0 := by
  obtain ⟨_,⟨x,rfl⟩,he,_⟩ := exists_max_infDist_globalClosure
    (profiles (Y := Y) (a := a) (b := b)) (Mail.rows_compact f) (Mail.rows_nonempty f)
  rw [← he]
  obtain ⟨h,hh⟩ := individual ha hb f x
  exact Metric.infDist_zero_of_mem (subset_closure (Set.mem_iUnion.mpr ⟨h,hh⟩))

end LogRank.Readout
