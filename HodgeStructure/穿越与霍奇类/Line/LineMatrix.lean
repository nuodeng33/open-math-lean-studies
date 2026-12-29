import LineChains

noncomputable section
namespace LineCost
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ray (v : ι → ℝ) : Matrix ι Unit ℝ := Matrix.of fun i _ => v i

def pol (C : Matrix ι ι ℝ) : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  fromBlocks (Matrix.of fun _ _ => 2) (ray (fun _ => 1))ᵀ (ray (fun _ => 1)) C

theorem polDet {C : Matrix ι ι ℝ} {a b : ℝ} (ha : a ≠ 0)
    (h : Witness C a b) : (pol C).det = a * (2-b) := by
  obtain ⟨hc,v,hv,hs⟩ := h
  let : Invertible C.det := invertibleOfNonzero (by rw [hc]; exact ha)
  let := Matrix.invertibleOfDetInvertible C
  have e : C * ray v = ray (fun _ => 1) := by
    ext i j
    exact congrFun hv i
  have g : ⅟C * ray (fun _ => 1) = ray v := by
    rw [← e,← Matrix.mul_assoc,invOf_mul_self,Matrix.one_mul]
  rw [pol,det_fromBlocks₂₂,hc,Matrix.mul_assoc,g,det_unique,Matrix.sub_apply]
  simp [Matrix.mul_apply,ray,hs]

set_option synthInstance.maxSize 512

abbrev Lines := (Fin 1 ⊕ Fin 2) ⊕ (Fin 2 ⊕ Fin 2) ⊕ (Fin 3 ⊕ Fin 4) ⊕ Fin 4

def C18 : Matrix Lines Lines ℝ :=
  join (join N1 N2) (join (join N2 N2) (join (join N3 N4) N4))

theorem eighteen : Witness C18 5400 (-63/2) := by
  have h := together (together single double)
    (together (together double double) (together (together triple four) four))
  norm_num at h
  convert! h using 1
  norm_num

theorem disc : (pol C18).det = 180900 := by
  rw [polDet (by norm_num : (5400 : ℝ) ≠ 0) eighteen]
  norm_num

theorem lengthThree :
    (-8:ℤ)*((180900:ℤ)/27) = -53600 ∧ ((-53600:ℤ) % 3 = 1) := by decide

end LineCost
