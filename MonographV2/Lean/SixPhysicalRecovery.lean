import MatrixCertificates.MultiplicationScaling

open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
abbrev P := ℝ[X]
def extend (V : Space ℝ) (p : P) : Space ℝ := V ⊔ Submodule.span ℝ {p}
theorem extend_old {V : Space ℝ} {p x : P} (hx : x∈V) : x∈extend V p :=
  Submodule.mem_sup_left hx
theorem extend_new (V : Space ℝ) (p : P) : p∈extend V p :=
  Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

def evenGenerator (T c : ℝ) : P := C T * (X^2+C c)
def oddGenerator (T γ : ℝ) : P := C (γ*T^2)*X

def freeSpan (Z U : P) : Space ℝ := Submodule.span ℝ ({1,U,Z,Z^2}:Set P)

theorem free1 (Z U : P) : (1:P)∈freeSpan Z U := Submodule.subset_span (by simp)
theorem freeU (Z U : P) : U∈freeSpan Z U := Submodule.subset_span (by simp)
theorem freeZ (Z U : P) : Z∈freeSpan Z U := Submodule.subset_span (by simp)
theorem freeZ2 (Z U : P) : Z^2∈freeSpan Z U := Submodule.subset_span (by simp)

theorem u_sq_relation (T c γ : ℝ) :
    (oddGenerator T γ)^2 =
      (γ^2*T^3) • (evenGenerator T c) + (-c*γ^2*T^4) • (1:P) := by
  unfold evenGenerator oddGenerator
  simp only [smul_eq_C_mul, map_mul, map_pow,map_neg]
  ring

theorem freeU2 (T c γ : ℝ) : (oddGenerator T γ)^2 ∈ freeSpan (evenGenerator T c) (oddGenerator T γ) := by
  rw [u_sq_relation]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (freeZ _ _))
    (Submodule.smul_mem _ _ (free1 _ _))

def Hpoly (Z U : P) (v z : ℝ) : P := Z^4+Z^3+v•(U*Z^2)+z•(U*Z)
def Lpoly (Z U : P) (d e : ℝ) : P := Z^2+d•Z+e•U

def hscalar (d e v z : ℝ) := z-e-v*d+2*d*e

def Hopoly (Z U : P) (v z d e lam a b : ℝ) : P :=
  Hpoly Z U v z + lam•(Z^2)+((1-d)*lam+a)•Z+((v-e)*lam+b)•U

def Tpoly (Z U : P) (v z d e lam a b : ℝ) : P :=
  Hpoly Z U v z * Lpoly Z U d e +
    a • (Lpoly Z U d e * Z) +
    b • (Lpoly Z U d e * U) -
    (hscalar d e v z*lam) • (U*Z)

theorem Hproduct_identity (Z U : P) (v z : ℝ) :
    (Z^2+z•U)*(Z^2+Z+(v-z)•U) = Hpoly Z U v z + (z*(v-z))•(U^2) := by
  unfold Hpoly
  simp only [smul_eq_C_mul,map_mul,map_sub]
  ring

theorem Tproduct_identity (Z U : P) (v z d e lam a b : ℝ) :
    Hopoly Z U v z d e lam a b * Lpoly Z U d e =
      Tpoly Z U v z d e lam a b + lam•Hpoly Z U v z +
        (lam*(1-d)*d)•(Z^2) + (lam*(v-e)*e)•(U^2) := by
  unfold Hopoly Tpoly Lpoly Hpoly hscalar
  simp only [smul_eq_C_mul,map_mul,map_add,map_sub,map_one, map_ofNat]
  ring

/-- Exact six-product readout of the genuine B-cone system. The two residual
conditions here are precisely the two sets of slot equations; the algebraic
proof connecting the twelve source equations to these conditions is separate. -/
theorem six_physical_recovery (T c γ v z d e lam a b : ℝ) (J D F G target : P)
    (hJ : J∈extend (extend (freeSpan (evenGenerator T c) (oddGenerator T γ))
        (Hpoly (evenGenerator T c) (oddGenerator T γ) v z))
        (Tpoly (evenGenerator T c) (oddGenerator T γ) v z d e lam a b))
    (hD : D∈extend (extend (freeSpan (evenGenerator T c) (oddGenerator T γ))
        (Hpoly (evenGenerator T c) (oddGenerator T γ) v z))
        (Tpoly (evenGenerator T c) (oddGenerator T γ) v z d e lam a b))
    (hG : G∈extend (extend (freeSpan (evenGenerator T c) (oddGenerator T γ))
        (Hpoly (evenGenerator T c) (oddGenerator T γ) v z))
        (Tpoly (evenGenerator T c) (oddGenerator T γ) v z d e lam a b))
    (hF : F-J*D∈extend (extend (freeSpan (evenGenerator T c) (oddGenerator T γ))
        (Hpoly (evenGenerator T c) (oddGenerator T γ) v z))
        (Tpoly (evenGenerator T c) (oddGenerator T γ) v z d e lam a b))
    (hW : target-F*G∈extend (extend (freeSpan (evenGenerator T c) (oddGenerator T γ))
        (Hpoly (evenGenerator T c) (oddGenerator T γ) v z))
        (Tpoly (evenGenerator T c) (oddGenerator T γ) v z d e lam a b)) :
    Computes (inputs ℝ) 6 target := by
  let Z := evenGenerator T c
  let U := oddGenerator T γ
  let H := Hpoly Z U v z
  let L := Lpoly Z U d e
  let Ho := Hopoly Z U v z d e lam a b
  let T0 := Tpoly Z U v z d e lam a b
  let E := freeSpan Z U
  let V := extend (extend E H) T0
  let V1 := extend (inputs ℝ) ((X:P)*X)
  let V2 := extend V1 (Z*Z)
  let C3 := (Z^2+z•U)*(Z^2+Z+(v-z)•U)
  let V3 := extend V2 C3
  let V4 := extend V3 (Ho*L)
  let V5 := extend V4 (J*D)
  let V6 := extend V5 (F*G)
  have x0 : (X:P)∈inputs ℝ := Submodule.subset_span (by simp)
  have o0 : (1:P)∈inputs ℝ := Submodule.subset_span (by simp)
  have x1 : (X:P)∈V1 := extend_old x0
  have o1 : (1:P)∈V1 := extend_old o0
  have sq1 : (X:P)^2∈V1 := by rw [pow_two]; exact extend_new _ _
  have z1 : Z∈V1 := by
    change C T * ((X:P)^2+C c)∈V1
    rw [← smul_eq_C_mul,show C c = c • (1:P) by simp [smul_eq_C_mul]]
    exact Submodule.smul_mem _ _ (Submodule.add_mem _ sq1 (Submodule.smul_mem _ _ o1))
  have u1 : U∈V1 := by
    change C (γ*T^2)*X∈V1
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ x1
  have z2 : Z^2∈V2 := by rw [pow_two]; exact extend_new _ _
  have e2 : E≤V2 := by
    apply Submodule.span_le.mpr
    intro y hy
    simp only [mem_insert_iff,mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · exact extend_old o1
    · exact extend_old u1
    · exact extend_old z1
    · exact z2
  have f3 : Z^2+z•U∈V2 := V2.add_mem z2 (V2.smul_mem _ (extend_old u1))
  have g3 : Z^2+Z+(v-z)•U∈V2 :=
    V2.add_mem (V2.add_mem z2 (extend_old z1)) (V2.smul_mem _ (extend_old u1))
  have h3 : H∈V3 := by
    have hp : C3∈V3 := extend_new _ _
    have hrel : C3=H+(z*(v-z))•U^2 := Hproduct_identity Z U v z
    rw [hrel] at hp
    have hu : U^2∈E := freeU2 T c γ
    have ht := V3.sub_mem hp (V3.smul_mem (z*(v-z)) (extend_old (e2 hu)))
    simpa only [add_sub_cancel_right] using ht
  have e3 : E≤V3 := e2.trans le_sup_left
  have hEH3 : extend E H≤V3 := by
    apply sup_le e3
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr h3
  have ho3 : Ho∈V3 := by
    change H+lam•(Z^2)+((1-d)*lam+a)•Z+((v-e)*lam+b)•U∈V3
    exact V3.add_mem (V3.add_mem (V3.add_mem h3 (V3.smul_mem _ (e3 (freeZ2 _ _))))
      (V3.smul_mem _ (e3 (freeZ _ _)))) (V3.smul_mem _ (e3 (freeU _ _)))
  have l3 : L∈V3 := by
    change Z^2+d•Z+e•U∈V3
    exact V3.add_mem (V3.add_mem (e3 (freeZ2 _ _)) (V3.smul_mem _ (e3 (freeZ _ _))))
      (V3.smul_mem _ (e3 (freeU _ _)))
  have t4 : T0∈V4 := by
    have hp : Ho*L∈V4 := extend_new _ _
    have hrel : Ho*L=T0+lam•H+(lam*(1-d)*d)•(Z^2)+(lam*(v-e)*e)•(U^2) :=
      Tproduct_identity Z U v z d e lam a b
    rw [hrel] at hp
    have hu : U^2∈E := freeU2 T c γ
    have hz := V4.sub_mem (V4.sub_mem (V4.sub_mem hp
      (V4.smul_mem (lam*(v-e)*e) (extend_old (e3 hu))))
      (V4.smul_mem (lam*(1-d)*d) (extend_old (e3 (freeZ2 _ _)))))
      (V4.smul_mem lam (extend_old h3))
    simpa only [add_sub_cancel_right] using hz
  have v4 : V≤V4 := by
    apply sup_le (hEH3.trans le_sup_left)
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr t4
  have f5 : F∈V5 := by
    have hp : F-J*D∈V5 := extend_old (v4 hF)
    have hh := V5.add_mem hp (extend_new V4 (J*D))
    simpa only [sub_add_cancel] using hh
  have target6 : target∈V6 := by
    have hp : target-F*G∈V6 := extend_old (extend_old (v4 hW))
    have hh := V6.add_mem hp (extend_new V5 (F*G))
    simpa only [sub_add_cancel] using hh
  exact .gate x0 x0 (.gate z1 z1 (.gate f3 g3 (.gate ho3 l3
    (.gate (v4 hJ) (v4 hD) (.gate f5 (extend_old (v4 hG)) (.finish target6))))))

#print axioms six_physical_recovery
end
end ChapterSixVolume
