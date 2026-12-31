import MovingSpread
import MovingUnitary

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

def localPart (R : Submodule ℂ (Blocks I N)) (J : Finset I) :
    Submodule ℂ (Blocks I N) where
  carrier := {x | x ∈ R ∧ ∀ i, i ∉ J → x i = 0}
  zero_mem' := ⟨R.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,hxz⟩ ⟨hy,hyz⟩
    refine ⟨R.add_mem hx hy,fun i hi => ?_⟩
    rw [Pi.add_apply,hxz i hi,hyz i hi,add_zero]
  smul_mem' := by
    rintro c x ⟨hx,hxz⟩
    refine ⟨R.smul_mem c hx,fun i hi => ?_⟩
    rw [Pi.smul_apply,hxz i hi,smul_zero]

theorem rank_strict {A B : Type*} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] {f : A →ₗ[ℂ] B} {x : A} (hn : x≠0) (hx : f x=0) :
    finrank ℂ f.range < finrank ℂ A := by
  have hk : f.ker ≠ ⊥ := fun h => hn (LinearMap.ker_eq_bot'.mp h x hx)
  have hpos := mt Submodule.finrank_eq_zero.mp hk
  have hr := f.finrank_range_add_finrank_ker
  omega

variable [DecidableEq N]

theorem avoid (R : Submodule ℂ (Blocks I N))
    (hr : ∀ J, finrank ℂ (localPart R J) ≤ J.card*(2*Fintype.card N-1)) :
    ∃ g : Blocks I N, star g*g=1 ∧
      Function.Injective ((test g).domRestrict R) := by
  classical
  obtain ⟨g,hg,hm⟩ := unit_peak (localPart R)
  refine ⟨g,hg,LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)⟩
  intro x hx
  change test g x.val=0 at hx
  by_contra hn
  let J := Finset.univ.filter fun i => x.val i ≠0
  have hj (i : I) : i ∈ J ↔ x.val i ≠0 := by simp [J]
  let y : localPart R J := ⟨x.val,x.property,fun i hi => by_contra fun hp => hi ((hj i).mpr hp)⟩
  have yn : y ≠ 0 := fun h => hn (Subtype.ext (congrArg (fun z : localPart R J => z.val) h))
  let L := (test g).domRestrict (localPart R J)
  have lt : finrank ℂ L.range < finrank ℂ (localPart R J) :=
    rank_strict (f:=L) yn hx
  have low := orbit_floor J (turn g x.val) (fun i => congrFun hx i.val)
    (fun i => turn_blocks (unit_inj hg) _ _ ((hj _).mp i.property))
  have sub : (test.flip (turn g x.val)).range ≤ L.range := by
    rintro _ ⟨h,rfl⟩
    change test h (turn g x.val) ∈ _
    exact hm J y hx h
  exact (lt.trans_le (hr J)).not_ge (low.trans (Submodule.finrank_mono sub))

theorem unit_avoid (R : Submodule ℂ (Blocks I N))
    (hr : ∀ J, finrank ℂ (localPart R J) ≤ J.card*(2*Fintype.card N-1)) :
    ∃ g : Blocks I N, star g*g=1 ∧ g*star g=1 ∧
      ∀ x ∈ R, (∀ i, g i*x i+(g i*x i)ᵀ=0) → x=0 := by
  obtain ⟨g,hg,hm⟩ := avoid R hr
  refine ⟨g,hg,both_unit hg,?_⟩
  intro x hx ht
  have h : (⟨x,hx⟩ : R)=0 :=
    LinearMap.ker_eq_bot'.mp (LinearMap.ker_eq_bot.mpr hm) _ (funext ht)
  exact congrArg Subtype.val h

end MovingSource
