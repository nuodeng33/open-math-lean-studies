module

public import MAISDecayWitness

@[expose] public section

/-! A complete local witness criterion. The center data required below
consist only of cell counts/signs, one effective-output derivative and
strict inequalities in the finite incident input masks. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay Filter Topology Set Asymptotics
open scoped Classical

variable {J : Type} [Fintype J] {C : J → Cell} {r : ℝ}

def liftCLM (C : J → Cell) : Plane J →L[ℝ] Weights J S5 :=
  LinearMap.toContinuousLinearMap {
    toFun := liftPlane C
    map_add' := by
      intro x y
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · funext j a
        by_cases h : (C j).A a <;> simp [liftPlane,Cell.xu,h] <;> ring
      · funext j b
        by_cases h : (C j).B b <;> simp [liftPlane,Cell.xv,h] <;> ring
    map_smul' := by
      intro s x
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · funext j a
        by_cases h : (C j).A a <;> simp [liftPlane,Cell.xu,h] <;> ring
      · funext j b
        by_cases h : (C j).B b <;> simp [liftPlane,Cell.xv,h] <;> ring }

theorem Balance.face (hb : Balance C r) (hc : ∀ j, (C j).Regular) (hr : 0 < r) :
    ∃ K > 0, ∀ᶠ z in 𝓝 (network C), mixedMap (network C) z = 0 → FaceAt r K (network C) z := by
  obtain ⟨Q,hQ,hq⟩ := hb.projection hc hr
  obtain ⟨k,hk,hv⟩ := (hb.witness_control hc hr hq).exists_pos
  obtain ⟨P,ht,h0,hP⟩ := plane_section hc
  have hpt : Tendsto P (𝓝 (network C)) (𝓝 (initial C)) := by
    simpa only [h0] using ht.tendsto (network C)
  have hd := hpt.eventually ((witness_delta C Q hc hQ).and hv.bound)
  have hz := (closed_charts (ι:=J) (G:=S5) r).shrink (network C)
  refine ⟨(‖liftCLM C‖+1)*k,by positivity,?_⟩
  filter_upwards [hd,near_plane hc,hz] with z h hs hz' he
  let p := P z
  let v := witness C Q p
  have hp : liftPlane C p = z := hP z he
  obtain ⟨hx,hd'⟩ := h.1
  have hw : ‖v‖ ≤ k * Real.sqrt (restricted C r p - restricted C r (initial C)) := by
    simpa only [scale,excess,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using h.2
  obtain ⟨hL,hE⟩ := hs p hp
  obtain ⟨hL₀,hE₀⟩ := initial_scores hc
  unfold FaceAt
  rw [hL,hL₀,hE,hE₀]
  refine ⟨sub_nonneg.mp ((dataGap_nonneg _ _).trans (hb.bounds hc hr p).1),?_,liftPlane C v,?_,?_⟩
  · intro heq
    rw [heq,sub_self,Real.sqrt_zero,mul_zero] at hw
    have hv0 : v = 0 := norm_le_zero_iff.mp hw
    change blocks C (deltaEff p v) = scores C p - scores C (initial C) at hx
    have hv' : deltaEff p v = 0 := by rw [hv0]; funext j c; simp [deltaEff]
    rw [hv', map_zero] at hx
    exact sub_eq_zero.mp hx.symm
  · change ‖liftCLM C v‖ ≤ _
    rw [mul_assoc]
    exact ((liftCLM C).le_opNorm v).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      hw (norm_nonneg _) (by positivity))
  · intro m hm
    rw [← hp, plane_derivative hc (hz' m hm)]
    exact hb.upper hc hx hd' hr.le

theorem Balance.geometry (hb : Balance C r) (hc : ∀ j, (C j).Regular) (hr : 0 < r)
    {δ : ℝ} (hδ : 0 < δ) (hs : Sharp r δ (network C)) : localGeometry r C := by
  obtain ⟨K,hK,hf⟩ := hb.face hc hr
  exact hs.local hδ hK hf

#print axioms Balance.face
#print axioms Balance.geometry
end
end MAIS.CosetSelection
