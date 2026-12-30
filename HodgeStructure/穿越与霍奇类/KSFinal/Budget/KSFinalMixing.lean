import KSFinalNormalize

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}

variable {I : Type} {K : I → IntermediateField ℚ ℝ}

namespace Readings
variable (r : Readings (Bundle K))

theorem joint_scalar (d h : ℚ) (v : Fin 4 → Fin 4 → ℚ)
    (g : ∀ i, (∑ j, ∑ k, eval₀ K i (r.xcoef d h j * r.ycoef h k) * (v j k:ℝ)) = 0)
    (f : Bundle K →ₗ[ℚ] ℚ) :
    ∑ j, ∑ k, f (r.xcoef d h j * r.ycoef h k) * v j k = 0 := by
  let z := ∑ j, ∑ k, v j k • (r.xcoef d h j * r.ycoef h k)
  have hz : z = 0 := by
    funext i
    apply Subtype.ext
    change eval₀ K i z = 0
    unfold z
    simp only [map_sum,map_smul,Rat.smul_def]
    simpa only [mul_comm] using g i
  have hh := congrArg f hz
  unfold z at hh
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  simpa only [mul_comm] using hh

theorem recover_reading {n : ℕ} (h : ℚ) (hg : r.good d h) (T : ArrayT ℚ n)
    (hm : ∀ i, action (periodV ℝ d ((r.frames d h hg).x i) ((r.frames d h hg).y i))
      (liftArray T) = 0) (f : Bundle K →ₗ[ℚ] ℚ) : action (r.reading d h f) T = 0 := by
  have hh (i) := r.unnormalized h hg i T (hm i)
  change linearAction T (r.reading d h f)=0
  funext z
  simp only [reading,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  apply r.joint_scalar d h (fun j k => action (col d j k) T z) _ f
  intro i
  have ht := hh i
  rw [bilinear] at ht
  change linearAction (liftArray T) _ = 0 at ht
  simp only [map_sum,map_smul,action_cast] at ht
  have hu := congrFun ht z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,liftArray] at hu
  exact hu

theorem every_tensor (h : ℚ) (hg : r.good d h) (he : r.generated d h = rotations d) :
    (r.frames d h hg).all := by
  intro n T
  constructor
  · intro hm u v _ _ huv
    have hz : r.generated d h ≤ LinearMap.ker (linearAction T) :=
      r.generated_le _ _ _ (stabilizer_closed T) (r.recover_reading h hg T hm)
    rw [he] at hz
    apply all_actions d T _ u v huv
    exact fun i j hij => LinearMap.mem_ker.mp (hz (in_rot i j hij))
  · intro hm i
    let F := r.frames d h hg
    exact hm (F.x i) (F.y i) (F.norm_left i) (F.norm_right i) (F.orthogonal i)

theorem punctured [Finite I] (hd : 0<d) (ha : ∀ i, r.separate i) :
    ∀ᶠ h in 𝓝[>] (0:ℚ), ∃ hg : r.good d h, (r.frames d h hg).all := by
  have hs := (r.all_small hd ha).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hh := (r.eventually_good d).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [hs,hh,self_mem_nhdsWithin] with h ha hg hp
  exact ⟨hg,r.every_tensor h hg (ha (ne_of_gt hp))⟩

include r in
theorem family_exists [Finite I] (hd : 0 < d) (ha : ∀ i, r.separate i) : ∃ F : FamilyData K d, F.all := by
  obtain ⟨h,hg,he⟩ := (r.punctured hd ha).exists
  exact ⟨r.frames d h hg,he⟩

end Readings

end Budget
end
end KSFinal
