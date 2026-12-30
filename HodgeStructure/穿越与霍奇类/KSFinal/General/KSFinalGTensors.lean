import KSFinalGArrays

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {I A : Type} [CommRing A] [Algebra ℚ A]

variable {n : ℕ}

def Frames.detect (s : Shape m r) (D : Domain I A) (F : Frames s D) : Prop :=
  ∀ n, ∀ T : ArrayT (Axis m r) ℚ n,
    (∀ i, action (s.turn (F.X i) (F.Y i)) (liftArray T) = 0) ↔
    ∀ x y, s.legal x y → action (s.turn x y) (liftArray T) = 0

theorem all_actions (s : Shape m r) (T : ArrayT (Axis m r) ℚ n)
    (h : s.rotations ≤ LinearMap.ker (linearAction T)) (x y : Axis m r → ℝ) :
    action (s.turn x y) (liftArray T) = 0 := by
  have hh (i j) : action (s.rot i j) T = 0 :=
    LinearMap.mem_ker.mp (h (s.in_rot i j))
  have hz : liftArray (0 : ArrayT (Axis m r) ℚ n) = 0 := by
    funext k
    simp [liftArray]
  change linearAction (liftArray T) (s.turn x y)=0
  simp only [Shape.turn,map_sum,map_smul,action_cast,hh,hz,smul_zero,Finset.sum_const_zero]

namespace Chart
variable (t : Chart m A) (s : Shape m r) (D : Domain I A)

theorem joint_scalar (h : ℚ) (z : Option (Fin m) → Option (Fin r) → ℚ)
    (g : ∀ i, (∑ j, ∑ k, D.val i (t.xc s h j * t.yc s h k) * (z j k:ℝ)) = 0)
    (f : A →ₗ[ℚ] ℚ) :
    ∑ j, ∑ k, f (t.xc s h j * t.yc s h k) * z j k = 0 := by
  let Z := ∑ j, ∑ k, z j k • (t.xc s h j * t.yc s h k)
  have hz : Z = 0 := by
    apply D.detect
    intro i
    unfold Z
    simp only [map_sum,map_smul,Rat.smul_def]
    simpa only [mul_comm] using g i
  have hh := congrArg f hz
  unfold Z at hh
  simp only [map_sum,map_smul,smul_eq_mul,map_zero] at hh
  simpa only [mul_comm] using hh

theorem recover_reading (h : ℚ) (u v : A) (hn : t.normal s D h u v)
    (T : ArrayT (Axis m r) ℚ n)
    (hm : ∀ i, action (s.turn ((t.frames s D h u v hn).X i)
      ((t.frames s D h u v hn).Y i)) (liftArray T) = 0) (f : A →ₗ[ℚ] ℚ) :
    action (t.reading s h f) T=0 := by
  change linearAction T (t.reading s h f)=0
  funext z
  simp only [reading,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
  apply t.joint_scalar s D h (fun j k => action (s.rot (ia j) (ib k)) T z) _ f
  intro i
  have ht := hm i
  rw [normalized_turn] at ht
  change linearAction (liftArray T) (_ • _) = 0 at ht
  rw [map_smul] at ht
  have hu := (smul_eq_zero.mp ht).resolve_left (t.normal_nonzero s D hn i)
  rw [raw_turn] at hu
  simp only [map_sum,map_smul,action_cast] at hu
  have hh := congrFun hu z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,liftArray] at hh
  exact hh

theorem every_tensor (h : ℚ) (u v : A) (hn : t.normal s D h u v)
    (he : t.generated s h = s.rotations) : Frames.detect s D (t.frames s D h u v hn) := by
  intro n T
  constructor
  · intro hm x y _
    apply all_actions s T _ x y
    rw [← he]
    exact t.generated_le s _ _ (stabilizer_closed T) (t.recover_reading s D h u v hn T hm)
  intro hm i
  let F := t.frames s D h u v hn
  exact hm (F.X i) (F.Y i) (F.legal i)

theorem punctured [Finite I] :
    ∀ᶠ h in 𝓝[>] (0:ℚ), ∃ u v, ∃ hn : t.normal s D h u v,
      Frames.detect s D (t.frames s D h u v hn) := by
  have hs := (t.all_small s).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hh := (t.eventually_normal s D).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [hs,hh,self_mem_nhdsWithin] with h ha he hp
  obtain ⟨u,v,hn⟩ := he
  exact ⟨u,v,hn,t.every_tensor s D h u v hn (ha (ne_of_gt hp))⟩

end Chart

end Standard
end
end KSFinal
