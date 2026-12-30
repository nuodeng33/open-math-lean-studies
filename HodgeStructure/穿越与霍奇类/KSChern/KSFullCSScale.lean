import KSFullCSGauge

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy
variable {G : Deck N} {A B : Forms N}

def normalization : ℝ := (2*Real.pi)⁻¹
theorem positive : 0 < normalization := by unfold normalization; positivity

def normalized (A : Forms N) (t : T C) (i : Colour N) : M ℝ :=
  normalization • colours A t i

def scaled (N : Type*) [Fintype N] [DecidableEq N] :=
  normalization • symbol N

theorem normalizedSymbol (a : Descends G A) (J : M ℝ) (t : T C) (i : Colour N) :
    scaled N (bar a.smoothness J * bar a.smoothness J) t i = antiPart J (normalized A t i) := by
  change normalization • symbol N (bar a.smoothness J * bar a.smoothness J) t i = _
  rw [actualSymbol a,normalized,antiPart,antiPart,KSEnergy.turn,KSEnergy.turn]
  simp only [mul_smul_comm,smul_mul_assoc,←smul_add,←smul_sub]
  rfl

theorem normalizedZero (a : Descends G A) (J : M ℝ)
    (h : scaled N (bar a.smoothness J * bar a.smoothness J) = 0) :
    bar a.smoothness J * bar a.smoothness J = 0 := by
  apply barZero a
  change normalization • (symbol N (bar a.smoothness J * bar a.smoothness J)) = 0 at h
  exact (smul_eq_zero.mp h).resolve_left positive.ne'

theorem skewNorm (A : Forms N) (t : T C) (i : Colour N) :
    (normalized A t i)ᵀ = -normalized A t i := by
  rw [normalized,colours,Matrix.transpose_smul,skewForms,smul_neg]

theorem normQ (A : Forms N) (t : T C) :
    curv (normalized A) t =
       fun i j k l => normalization^2 * curv (colours A) t i j k l := by
  funext i j k l
  simp only [curv,uSquare,normalized,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [sq4,Matrix.smul_apply,smul_eq_mul]
  ring

theorem normRead (A : Forms N) (t : T C) (u v w y : V) :
    read₄ (curv (normalized A) t) u v w y =
      normalization^2 * read₄ (curv (colours A) t) u v w y := by
  rw [normQ]
  have r := read₄_linear (curv (colours A) t) (curv (colours A) t)
     (normalization^2) 0 u v w y
  simp only [zero_mul,add_zero] at r
  exact r

theorem normContinuous (a : Descends G A) (i j k l : C) :
    Continuous (fun t => curv (normalized A) t i j k l) := by
  simp_rw [normQ]
  exact continuous_const.mul (a.continuous i j k l)

theorem normHomologous (a : Descends G A) (b : Descends G B) :
    homologous (curv (normalized A)) (curv (normalized B)) := by
  obtain ⟨w,p,q,e⟩ := transgression a b
  refine ⟨(normalization^2) • w,contDiff_const.smul p,?_,?_⟩
  · intro x n
    rw [Pi.smul_apply,Pi.smul_apply,q]
  intro x v
  rw [extDeriv_smul,smul_apply,smul_eq_mul,e,normRead,normRead,mul_sub]

end
end KSChern
