import CycGauge

/-! Successive augmentation quotients and a division-free way to raise the level. -/
namespace CycLevels
open Finset CycGauge
variable {N : ℕ} [NeZero N]

def level (k : ℕ) (f : Row N) : Prop :=
  ∃ a : Row N, mass a = 0 ∧ diff^[k] a = f

def code (f : Row N) : ZMod N := (mass (integ f) : ZMod N)

theorem base {f : Row N} : level 0 f ↔ mass f = 0 := by
  constructor
  · rintro ⟨a,ha,e⟩
    change a=f at e
    exact e ▸ ha
  · exact fun h => ⟨f,h,rfl⟩

theorem inside {f : Row N} {k : ℕ} (h : level k f) : mass f = 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  cases k with
  | zero => exact ha
  | succ k => rw [Function.iterate_succ_apply',zeroMass]

theorem down {f : Row N} {k : ℕ} (h : level (k+1) f) : level k f := by
  obtain ⟨a,_,rfl⟩ := h
  exact ⟨diff a,zeroMass a,rfl⟩

theorem move {f : Row N} {k : ℕ} (h : level k f) : level (k+1) (diff f) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,ha,Function.iterate_succ_apply' diff k a⟩

theorem cancel {f : Row N} {k : ℕ} (hf : mass f = 0)
    (h : level (k+1) (diff f)) : level k f := by
  obtain ⟨a,ha,e⟩ := h
  rw [Function.iterate_succ_apply'] at e
  have hh : level k (diff^[k] a) := ⟨a,ha,rfl⟩
  exact injective (inside hh) hf e ▸ hh

theorem liftMass (f : Row N) :
    level 1 (diff f) ↔ (N : ℤ) ∣ mass f := by
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨c,hc⟩ := kernel (show diff f = diff a from e.symm)
    have he := congrArg mass hc
    rw [massSub,ha,sub_zero,massConst] at he
    exact ⟨c,he⟩
  · rintro ⟨c,hc⟩
    refine ⟨f - (fun _ => c),?_,?_⟩
    · rw [massSub,massConst,hc,sub_self]
    · change diff (f - (fun _ => c)) = diff f
      rw [diffSub,show diff (fun _ : ZMod N => c) = 0 from funext fun _ => sub_self _,
        sub_zero]

theorem codeDiff (f : Row N) : code (diff f) = (mass f : ZMod N) := by
  obtain ⟨c,hc⟩ := kernel (recovers _ (zeroMass f))
  have he := congrArg mass hc
  rw [massSub,massConst] at he
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mpr ⟨c,he⟩ |>.symm

theorem codeSub (f a : Row N) : code (f-a) = code f - code a := by
  have hh : integ (f-a) = integ f - integ a := by
    funext k
    simp [integ,sum_sub_distrib]
  rw [code,hh,massSub,Int.cast_sub,code,code]

theorem test {f : Row N} (hf : mass f=0) : code f = 0 ↔ level 1 f := by
  obtain ⟨a,rfl⟩ := (primitive _).mpr hf
  rw [codeDiff,ZMod.intCast_zmod_eq_zero_iff_dvd,liftMass]

theorem fibers {f a : Row N} (hf : mass f=0) (ha : mass a=0) :
    code f = code a ↔ level 1 (f-a) := by
  have he : mass (f-a)=0 := by rw [massSub,hf,ha,sub_zero]
  rw [← test he,codeSub,sub_eq_zero]

theorem every (z : ZMod N) : ∃ f : Row N, mass f=0 ∧ code f=z := by
  let a : Row N := fun j => if j = 0 then z.val else 0
  refine ⟨diff a,zeroMass _,?_⟩
  simp [codeDiff,mass,a]

theorem raise {f : Row N} {k : ℕ} (h : level k f) : level (k+1) ((N:ℤ) • f) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,e⟩ := stepUp ha
  refine ⟨b,hb,?_⟩
  rw [Function.iterate_succ_apply,e]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' diff k a]
    funext i
    simp [diff,mul_sub]

end CycLevels
