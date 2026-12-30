import KSFullTagTorsion

namespace KSTag
open KSSeed KSOuter KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section

def center (x : Surface) : Surface := (KSTorus.divided (n:=2) (by decide) x).choose

theorem centerEq (x : Surface) : center x+center x = x := by
  rw [←two_nsmul]
  exact (KSTorus.divided (n:=2) (by decide) x).choose_spec

def middle (x y : Surface) (k : Fin 16) : Surface := center (x+y)+(halves k).val

theorem middleEq (x y : Surface) (k : Fin 16) :
    middle x y k + middle x y k - x = y := by
  have h := (halves k).property
  rw [middle,add_add_add_comm,centerEq,h,add_zero,add_sub_cancel_left]

theorem middleInj (x y : Surface) : Function.Injective (middle x y) := by
  intro i j h
  exact halves.injective (Subtype.ext (add_left_cancel h))

theorem middleAll (x y u : Surface) (e : u+u-x = y) : ∃ k, middle x y k = u := by
  have h : (u-center (x+y))+(u-center (x+y)) = 0 := by
    rw [sub_add_sub_comm,centerEq,←e]
    abel
  let r : Half := ⟨_,h⟩
  refine ⟨halves.symm r,?_⟩
  rw [middle,halves.apply_symm_apply]
  exact add_sub_cancel _ _

abbrev Mark := Surface × Surface

abbrev extra (b : Bool) := if b then 16 else 1

def both : (b : Bool) → KSGrid.All (extra b) → Mark
  | false, (i,j,_) => (label i,label j)
  | true, (i,j,k) => (label i,middle (label i) (label j) k)

def tail (b : Bool) (p : Mark) :=
  if b then p.2+p.2-p.1 else p.2

theorem readBoth (b : Bool) (a : KSGrid.All (extra b)) :
    (both b a).1 = label a.1 ∧ tail b (both b a) = label a.2.1 := by
  rcases a with ⟨i,j,k⟩
  cases b
  · exact ⟨rfl,rfl⟩
  exact ⟨rfl,middleEq _ _ _⟩

theorem bothInjective (b : Bool) : Function.Injective (both b) := by
  rintro ⟨i,j,k⟩ ⟨r,s,t⟩ h
  have u := labelInjective (show label i = label r by
    simpa only [(readBoth b (i,j,k)).1,(readBoth b (r,s,t)).1] using congrArg Prod.fst h)
  have v := labelInjective (show label j = label s by
    simpa only [(readBoth b (i,j,k)).2,(readBoth b (r,s,t)).2] using congrArg (tail b) h)
  subst r
  subst s
  cases b
  · exact congrArg (fun l : Fin 1 => (i,j,l)) (Subsingleton.elim (α:=Fin 1) k t)
  exact congrArg (fun l : Fin 16 => (i,j,l)) (middleInj _ _ (congrArg Prod.snd h))

theorem bothRange (b : Bool) (p : Mark) :
    (induce Z p.1 = 0 ∧ induce Z (tail b p) = 0) ↔ ∃ k, both b k = p := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨i,e⟩ := labelRange.mp u
    obtain ⟨j,f⟩ := labelRange.mp v
    cases b
    · exact ⟨(i,j,(0:Fin 1)),Prod.ext e f⟩
    obtain ⟨k,r⟩ := middleAll (label i) (label j) p.2 (by rw [e,f];rfl)
    exact ⟨(i,j,k),Prod.ext e r⟩
  rintro ⟨k,rfl⟩
  rw [(readBoth b k).1,(readBoth b k).2]
  exact ⟨labelKernel _,labelKernel _⟩

end
end KSTag