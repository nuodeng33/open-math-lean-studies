import KSFinalAdSquare

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


def ia : Fin 4 → Fin 8 := Fin.cons 1 negFirst
def ib : Fin 4 → Fin 8 := Fin.cons 2 negLast

def col (d : ℚ) (i j : Fin 4) := eV d (ia i) * eV d (ib j)

theorem ia_ne_ib : ∀ i j, ia i ≠ ib j := by decide +kernel
theorem ia_ne : ∀ i j, i ≠ j → ia i ≠ ia j := by decide +kernel
theorem ib_ne : ∀ i j, i ≠ j → ib i ≠ ib j := by decide +kernel

theorem col_separate (i j k : Fin 4) (hi : k ≠ i) (hj : k ≠ j) :
    col d k k * col d i j = col d i j * col d k k :=
  TwoPairs.disjoint _ _ _ _ (eV_anti d _ _ (ia_ne k i hi)) (eV_anti d _ _ (ia_ne_ib _ _))
    (eV_anti d _ _ (ia_ne_ib i k).symm) (eV_anti d _ _ (ib_ne k j hj))

theorem col_diagonal (d : ℚ) (k i : Fin 4) :
    col d k k * col d i i = col d i i * col d k k := by
  by_cases hi : k=i
  · subst k
    rfl
  exact col_separate _ _ _ hi hi

theorem fst_equal (x y z : QMat) (v : ℚ)
    (hx : x*x = v • (1:QMat)) (hxy : x*y= -(y*x)) :
    x*y*(x*z) = (-v) • (y*z) := by
  rw [← mul_assoc,mul_assoc x y, ← show -(x*y)=y*x by rw [hxy,neg_neg],mul_neg,
    neg_mul,← mul_assoc x,hx,smul_mul_assoc,one_mul,smul_mul_assoc,neg_smul]

theorem snd_equal (x y z : QMat) (v : ℚ)
    (hy : y*y = v • (1:QMat)) (hyz : y*z= -(z*y)) :
    x*y*(z*y)=(-v) • (x*z) := by
  rw [← mul_assoc,mul_assoc x y,hyz,mul_neg,neg_mul,mul_assoc,mul_assoc,hy,
    mul_smul_comm,mul_smul_comm,mul_one,neg_smul]

theorem col_first (i j : Fin 4) (hi : i≠j) :
    col d i i * col d i j = -(col d i j * col d i i) := by
  rw [col,col,fst_equal _ _ _ _ (eV_square _ _) (eV_anti d _ _ (ia_ne_ib _ _)),
    fst_equal _ _ _ _ (eV_square _ _) (eV_anti d _ _ (ia_ne_ib _ _)),
    eV_anti d _ _ (ib_ne i j hi),smul_neg]

theorem col_last (i j : Fin 4) (hi : i≠j) :
    col d j j * col d i j = -(col d i j * col d j j) := by
  rw [col,col,snd_equal _ _ _ _ (eV_square _ _) (eV_anti d _ _ (ia_ne_ib i j).symm),
    snd_equal _ _ _ _ (eV_square _ _) (eV_anti d _ _ (ia_ne_ib j j).symm),
    eV_anti d _ _ (ia_ne j i hi.symm),smul_neg]

def size (d : ℚ) (i : Fin 4) := nuV d (ia i)*nuV d (ib i)

theorem col_square (d : ℚ) (i : Fin 4) :
    col d i i * col d i i = (-size d i) • (1:QMat) := by
  rw [col,size,fst_equal _ _ _ _ (eV_square _ _) (eV_anti d _ _ (ia_ne_ib _ _)),
    eV_square,smul_smul,neg_mul]

theorem first_size (d : ℚ) : size d 0=1 := by
  change nuV d 1*nuV d 2=1
  rw [(sample_weights d 0).1,(sample_weights d 0).2.1,one_mul]

theorem next_size (d : ℚ) (i : Fin 3) : size d i.succ=weight3 d i := by
  change nuV d (negFirst i) * nuV d (negLast i) = _
  obtain ⟨_,_,a,b⟩ := sample_weights d i
  rw [a,b,neg_mul_neg,mul_one]

end Quartic
end
end KSFinal
