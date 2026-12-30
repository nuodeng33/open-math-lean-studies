import KSFinalOddGram

namespace KSFinal
noncomputable section
namespace OddLie


open Standard
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Family ℚ I (Matrix J J ℚ)) {a b : ℕ}

def dot : Mixed I J a b →ₗ[ℚ] Module.Dual ℚ (Mixed I J a b) where
  toFun x :=
    { toFun := fun y => ∑ i, ∑ j, x i j*y i j
      map_add' y z := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
      map_smul' r y := by
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    simp only [Pi.add_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,add_mul,
      Finset.sum_add_distrib]
  map_smul' r y := by
    apply LinearMap.ext
    intro z
    simp only [Pi.smul_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,smul_eq_mul,
      RingHom.id_apply,Finset.mul_sum,mul_assoc]

omit [DecidableEq I] [DecidableEq J] in
theorem dot_nondeg {X : Type} [AddCommGroup X] [Module ℚ X]
    (T : X →ₗ[ℚ] Mixed I J a b) : nondeg dot T := by
  intro x hx
  have he : ∑ i, ∑ j, T x i j*T x i j=0 := hx x
  funext i j
  have hn (r) : 0≤∑ s, T x r s*T x r s :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hn r)).mp he i (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun s _ => mul_self_nonneg (T x i s))).mp h1 j (Finset.mem_univ _)
  exact (mul_eq_zero.mp h2).elim id id

def restricted (q : Mixed I J a b) := (D q).domRestrict (skew F)

def recoverMap (q : Mixed I J a b)
    (B : Mixed I J a b →ₗ[ℚ] Module.Dual ℚ (Mixed I J a b))
    (hb : nondeg B (restricted F q)) (ht : Function.Injective (restricted F q)) :
    Matrix I I ℚ →ₗ[ℚ] Mat J :=
  (skew F).subtype.comp ((readBack B (restricted F q) hb ht).comp (E q))

theorem recoverMap_eval (q : Mixed I J a b) (hg : diagonal F q)
    (B : Mixed I J a b →ₗ[ℚ] Module.Dual ℚ (Mixed I J a b))
    (hb : nondeg B (restricted F q)) (ht : Function.Injective (restricted F q))
    (i k : I) (hi : i≠k) :
    recoverMap F q B hb ht (turn F i k)=F.E i*F.E k := by
  let x : skew F := ⟨F.E i*F.E k,(rotations_in F _).mp (two_le F) i k hi⟩
  have he : E q (turn F i k) = restricted F q x := (hg i k hi).symm
  rw [recoverMap,LinearMap.comp_apply,LinearMap.comp_apply,he,readBack_eval]
  rfl

theorem unrestricted_odd (q : Mixed I J a b) (hn : Fintype.card I%2=1)
    (ha : a%2=1) (hlt : a<Fintype.card I) (hg : diagonal F q) (hq : q≠0) :
    ∃ hi : Function.Injective (restricted F q),
      ∀ i k, i≠k → recoverMap F q dot (dot_nondeg _) hi (turn F i k) = F.E i*F.E k :=
  ⟨mixed F q hn hg (odd_detect F q ha hlt hq),recoverMap_eval F q hg _ _ _⟩

end OddLie
end
end KSFinal
