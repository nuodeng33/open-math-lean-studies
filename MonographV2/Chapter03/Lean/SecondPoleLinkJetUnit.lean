import SecondPoleLinkJetTower
import SecondPoleLinkJetHeads

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {D E K : Type} [CommRing D] [IsDomain D] [Algebra ℚ D]
    [CommRing E] [Algebra ℚ E] [Field K] [Algebra ℚ K]

theorem paired_ordinary_zero (ι : D →+* K) (hi : Function.Injective ι)
    (ρ : D →+* E) (a p : D) (b : K)
    (ha : a≠0) (hb : b≠0) (hρ : ρ a=0)
    (x d h : D) (Y : (DualNumber K)[X]) (w : RowInput (DualNumber K))
    (y : Fin 31→D) (u : Fin 10→D)
    (hy : (NormalB.target (fun j => finiteScaleMonomial j.val (y j))).map
      (finiteDualScaleMap (eval₂RingHom ι (ι a)) b)=Y)
    (hu : ∀ j, finiteDualScaleMap (eval₂RingHom ι (ι a)) b
      (finiteScaleMonomial (finiteLowFieldColor j) (u j))=finiteLowFieldValues w 0 j)
    (j : ℕ)
    (he : (finiteConstantPaired Y (pairedLine w (jetBase (ι p)) (jetBase (ι x)) (jetBase (ι d)))
      (jetBase (ι p)*jetBase (ι h))).coeff j=0) :
    let Y' := NormalB.target (fun j => finiteJetMonomial j.val (ρ (y j)))
    let w' := pairedLine (finiteLowRowJet (ρ ∘ u)) (finiteBiScalar (ρ p))
      (finiteBiScalar (ρ x)) (finiteBiScalar (ρ d))
    finiteScalePick j ((finiteConstantPaired Y' w' (finiteBiScalar (ρ p*ρ h))).coeff j)=0 := by
  let Z := NormalB.target (fun j => finiteScaleMonomial j.val (y j))
  let m := fun s : D => finiteScaleMonomial 0 s
  let W := pairedLine (finiteLowRowMonomial u) (m p) (m x) (m d)
  let P := finiteConstantPaired Z W (m p*m h)
  let g := finiteScaleGrade (D:=D)
  let φ := finiteDualScaleMap (eval₂RingHom ι (ι a)) b
  let ψ := finiteDualScaleMap (finiteScaleJet ρ) 1
  have ht : Centered Z 32 := NormalB.target_top _
  have rat (c : ℚ) : g.pure 0 (algebraMap ℚ (DualNumber D[X]) c) := ⟨rfl,trivial⟩
  have h2 : g.pure 0 2 := by
    rw [←map_ofNat (algebraMap ℚ (DualNumber D[X])) 2]
    exact rat _
  have hp : g.pure 0 (m p) := finiteScaleMonomial_good 0 p
  have hq : ∀ k : Fin 10, g.pure (finiteLowFieldColor k)
      (finiteScaleMonomial (finiteLowFieldColor k) (u k)) :=
    fun k => finiteScaleMonomial_good _ _
  have hm (t : D) : g.pure 0 (m t) := finiteScaleMonomial_good 0 t
  have good : g.Good P := by
    refine paired_grade g rat ht (finiteScaleTarget_good y)
      W (m p*m h) (hq 0) (hq 1) (hq 2) (hq 3) (hq 4) ?_ (hq 5) ?_ ?_ ?_ ?_
    · exact g.mul hp (hm x)
    · exact g.add (g.mul h2 (hq 5)) (g.mul hp (hm d))
    · exact g.mul hp (hq 7)
    · exact g.mul hp (hq 8)
    exact g.mul hp (hm h)
  have hx (t : D) : φ (m t)=jetBase (ι t) := by
    apply TrivSqZeroExt.ext
    · change (C t).eval₂ ι (ι a) = ι t
      rw [eval₂_C]
    change b*(0:D[X]).eval₂ ι (ι a)=0
    rw [eval₂_zero,mul_zero]
  have hr (t : D) : ψ (m t)=finiteBiScalar (ρ t) :=
    finiteScaleMonomial_jet ρ 0 t
  have hY : Z.map φ=Y := hy
  have hW : mapRowInput φ W=pairedLine w (jetBase (ι p)) (jetBase (ι x)) (jetBase (ι d)) := by
    unfold W
    rw [pairedLine_map,finiteLowRow_actual_map φ w 0 u hu,hx,hx,hx]
    rfl
  have hP : φ (P.coeff j)=0 := by
    rw [←coeff_map]
    unfold P
    rw [finiteConstantPaired_map _ ht,hY,hW,map_mul,hx,hx]
    exact he
  have hres : finiteScalePick j (ψ (P.coeff j))=0 :=
    finiteScaleJet_sound ι hi ρ a ha hρ b hb j _ (good j) hP
  have hw : mapRowInput ψ W=pairedLine (finiteLowRowJet (ρ ∘ u)) (finiteBiScalar (ρ p))
      (finiteBiScalar (ρ x)) (finiteBiScalar (ρ d)) := by
    unfold W
    rw [pairedLine_map,show mapRowInput ψ (finiteLowRowMonomial u)=finiteLowRowJet (ρ ∘ u) from
      finiteLowRow_jet ρ u,hr,hr,hr]
  rw [←coeff_map] at hres
  unfold P at hres
  have hmap := finiteConstantPaired_map (R:=DualNumber D[X]) (S:=DualNumber (DualNumber E))
    ψ ht W (m p*m h)
  rw [hmap,
    show Z.map ψ=NormalB.target (fun k=>finiteJetMonomial k.val (ρ (y k))) from finiteScaleTarget_jet ρ y,
    hw,map_mul ψ,hr,hr,←map_mul finiteBiScalar] at hres
  exact hres

#print axioms paired_ordinary_zero
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
