import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-! Integral augmentation ideal of a cyclic group. We number the basis inversely,
so multiplication by g-1 is a forward cyclic difference. -/
namespace CycGauge
open Finset

abbrev Row (N : ℕ) := ZMod N → ℤ
variable {N : ℕ} [NeZero N]

def mass (f : Row N) : ℤ := ∑ i, f i
def diff (f : Row N) : Row N := fun i => f (i+1) - f i
def integ (f : Row N) : Row N := fun i => ∑ k ∈ range i.val, f k

theorem shift (f : Row N) (t : ZMod N) :
    (∑ i, f (i+t)) = mass f :=
  Fintype.sum_equiv (Equiv.addRight t) (fun i => f (i+t)) f (fun _ => rfl)

theorem zeroMass (f : Row N) : mass (diff f) = 0 := by
  unfold mass diff
  rw [sum_sub_distrib,shift]
  exact sub_self _

theorem ranged (f : Row N) : (∑ k ∈ range N, f k) = mass f := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (i : ZMod N)) N]
  exact Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ (fun i => by
    congr 1
    cases N with
    | zero => exact Fin.elim0 i
    | succ n => exact ZMod.natCast_zmod_val (n:=n+1) i)

theorem recovers (f : Row N) (hf : mass f = 0) : diff (integ f) = f := by
  funext i
  have h₀ := i.val_lt
  have h : integ f (i+1) = ∑ k ∈ range (i.val+1), f k := by
    by_cases hh : i.val+1 < N
    · have hv : (i+1).val = i.val+1 := by
        simpa using (ZMod.val_natCast_of_lt hh)
      rw [integ,hv]
    · have he : i.val+1=N := by omega
      have hz : i+1=0 := by
        simpa using congrArg (fun k : ℕ => (k : ZMod N)) he
      rw [he,ranged,hf,hz]
      simp [integ]
  rw [diff,h,sum_range_succ,integ,ZMod.natCast_zmod_val]
  abel

theorem primitive (f : Row N) : (∃ a, diff a = f) ↔ mass f = 0 :=
  ⟨fun ⟨a,h⟩ => h ▸ zeroMass a, fun h => ⟨integ f,recovers f h⟩⟩

theorem massSub (f a : Row N) : mass (f-a) = mass f - mass a := by
  simp [mass,sum_sub_distrib]

theorem massConst (c : ℤ) : mass (fun _ : ZMod N => c) = N*c := by
  simp [mass,ZMod.card]

omit [NeZero N] in
theorem diffSub (f a : Row N) : diff (f-a) = diff f - diff a := by
  funext i
  simp only [diff,Pi.sub_apply]
  abel

theorem constant {f : Row N} (h : diff f = 0) (i : ZMod N) : f i = f 0 := by
  have hi : ∀ k : ℕ, f k = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hh : f ((k : ZMod N)+1) - f k = 0 := congrFun h (k : ZMod N)
      rw [Nat.cast_succ, sub_eq_zero.mp hh,ih]
  simpa using hi i.val

theorem kernel {f a : Row N} (h : diff f = diff a) :
    ∃ c : ℤ, f-a = fun _ => c := by
  have hz : diff (f-a)=0 := by rw [diffSub,h,sub_self]
  exact ⟨(f-a) 0,funext fun i => constant hz i⟩

theorem injective {f a : Row N} (hf : mass f = 0) (ha : mass a = 0)
    (h : diff f = diff a) : f = a := by
  obtain ⟨c,e⟩ := kernel h
  have hc := congrArg mass e
  rw [massSub,hf,ha,massConst,sub_zero] at hc
  have hh : c = 0 := (mul_eq_zero.mp hc.symm).resolve_left (by exact_mod_cast NeZero.ne N)
  apply sub_eq_zero.mp
  rw [e,hh]
  rfl

theorem stepUp {f : Row N} (hf : mass f = 0) :
    ∃ a : Row N, mass a = 0 ∧ diff a = (N:ℤ) • f := by
  let b := integ f
  let c : Row N := fun _ => mass b
  refine ⟨(N:ℤ) • b - c,?_,?_⟩
  · rw [massSub,massConst,sub_eq_zero]
    simp [mass,mul_sum]
  · rw [diffSub]
    have hc : diff c = 0 := funext fun _ => sub_self _
    have hb : diff b = f := recovers f hf
    rw [hc,sub_zero,← hb]
    funext i
    simp [diff,mul_sub]

end CycGauge
