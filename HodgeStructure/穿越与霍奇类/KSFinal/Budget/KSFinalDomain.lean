import KSFinalReconstruction

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


variable {I : Type} {K : I → IntermediateField ℚ ℝ}

/-- A tuple in the direct product of the specified real fields. -/
abbrev Bundle {I : Type} (K : I → IntermediateField ℚ ℝ) := ∀ i, K i

def eval₀ (K : I → IntermediateField ℚ ℝ) (i : I) : Bundle K →ₐ[ℚ] ℝ :=
  (K i).val.comp (Pi.evalAlgHom ℚ (fun j => K j) i)


theorem eval₀_val (i : I) (x : Bundle K) : eval₀ K i x = (x i).val := rfl

structure FamilyData (K : I → IntermediateField ℚ ℝ) (d : ℚ) where
  x : I → Fin 8 → ℝ
  y : I → Fin 8 → ℝ
  left : ∀ i j, x i j ∈ K i
  right : ∀ i j, y i j ∈ K i
  norm_left : ∀ i, vDot ℝ d (x i) (x i) = 1
  norm_right : ∀ i, vDot ℝ d (y i) (y i) = 1
  orthogonal : ∀ i, vDot ℝ d (x i) (y i) = 0

def FamilyData.complete (F : FamilyData K d) : Prop :=
  ∀ z : QMat, (∀ i, intertwines ℝ d (F.x i) (F.y i) z) ↔ universal ℝ d z

def FamilyData.all (F : FamilyData K d) : Prop :=
  ∀ n, ∀ T : ArrayT ℚ n,
    (∀ i, action (periodV ℝ d (F.x i) (F.y i)) (liftArray T) = 0) ↔
      ∀ x y, vDot ℝ d x x=1 → vDot ℝ d y y=1 → vDot ℝ d x y=0 →
         action (periodV ℝ d x y) (liftArray T)=0

theorem FamilyData.all_complete (F : FamilyData K d) (h : F.all) : F.complete := by
  intro z
  constructor
  · intro hz u v hu hv huv
    apply (pair_intertwines huv z).mp
    exact (h _ _).mp (fun i => (pair_intertwines (F.orthogonal i) z).mpr (hz i)) _ _ hu hv huv
  · intro h' i
    exact h' _ _ (F.norm_left i) (F.norm_right i) (F.orthogonal i)

namespace Readings
variable (r : Readings (Bundle K))

def leftVector (d h : ℚ) : Fin 8 → Bundle K :=
  ![r.b h 0,r.a d h,0,0,r.b h 1,0,r.b h 2,0]
def rightVector (h : ℚ) : Fin 8 → Bundle K :=
  ![0,0,r.c h,r.e h 0,0,r.e h 1,0,r.e h 2]
def rawX (d h : ℚ) (i : I) : Fin 8 → ℝ := fun j => eval₀ K i (r.leftVector d h j)
def rawY (h : ℚ) (i : I) : Fin 8 → ℝ := fun j => eval₀ K i (r.rightVector h j)

def denX (d h : ℚ) (i : I) : ℝ := 1 - (h:ℝ)^2 * eval₀ K i (r.S d)
def denY (h : ℚ) (i : I) : ℝ := 1 - (h:ℝ)^4 * eval₀ K i r.T

def good (d h : ℚ) := ∀ i, r.denX d h i≠0 ∧ r.denY h i≠0

theorem eventually_good [Finite I] (d : ℚ) : ∀ᶠ h in 𝓝 (0:ℚ), r.good d h := by
  unfold good
  rw [Filter.eventually_all]
  intro i
  have ha : Continuous fun h => r.denX d h i := by unfold denX;fun_prop
  have hb : Continuous fun h => r.denY h i := by unfold denY;fun_prop
  exact (ha.continuousAt.eventually_ne (by simp [denX])).and
    (hb.continuousAt.eventually_ne (by simp [denY]))

theorem vDot_scaled (d : ℚ) (x y : Fin 8 → ℝ) (a b : ℝ) :
    vDot ℝ d (a • x) (b • y) = a*b*vDot ℝ d x y := by
  simp only [vDot,Pi.smul_apply,smul_eq_mul]
  ring

theorem raw_normX (d h : ℚ) (i : I) :
    vDot ℝ d (r.rawX d h i) (r.rawX d h i) = (r.denX d h i)^2 := by
  simp [vDot,rawX,leftVector,denX,a,b,S,Rat.smul_def]
  ring

theorem raw_normY (d h : ℚ) (i : I) :
    vDot ℝ d (r.rawY h i) (r.rawY h i) = (r.denY h i)^2 := by
  simp [vDot,rawY,rightVector,denY,c,e,T,Rat.smul_def]
  ring

theorem raw_perp (d h : ℚ) (i : I) :
    vDot ℝ d (r.rawX d h i) (r.rawY h i) = 0 := by
  simp [vDot,rawX,rawY,leftVector,rightVector]

end Readings

end Budget
end
end KSFinal
