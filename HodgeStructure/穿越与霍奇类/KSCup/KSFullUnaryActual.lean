import KSFullUnaryRegular

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ Sec Data V R X I)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (U : Data A)

def scale (r : R) : Coef A →+ Coef A where
  toFun x := r • x
  map_zero' := smul_zero _
  map_add' := smul_add _

def pair (b : Bool) : Pair (Coef A) where
  toAction := transport U
  l := scale (equations b).1
  r := scale (equations b).2
  left a x := by
    funext m
    exact U.normalAction a.2 (first b) (by cases b <;> decide) _
  right a x := by
    funext m
    exact U.normalAction a.2 (second b) (by cases b <;> decide) _
  regular := by
    intro x y h
    obtain ⟨w,e,t⟩ := syzygy (legitimate b) x y h
    refine ⟨-w,?_,?_⟩
    · change -((equations b).2 • -w) = _
      rw [smul_neg,neg_neg,←e]
    change (equations b).1 • -w = _
    rw [smul_neg,←t]
  mono := (legitimate b).first

variable (b : Bool)

theorem extension (u : Coef A) :
    (pair U b).extendsAt u ↔
     ∀ (a : KSPlane.Δ) m z, KSReframe.normal b z →
      (u m).val z = (U.move a.2 (u (m+a.1))).val z := by
  unfold Pair.extendsAt
  apply forall_congr'
  intro a
  have h : (∃ v w, (pair U b).l v+(pair U b).r w = u-(pair U b).move a u) ↔
      ideal (equations b) (u-(transport U).move a u) :=
    exists_congr fun _ => exists_congr fun _ => eq_comm
  rw [h,fullIdeal]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero

def realizes (F : V → A) (x : Arrow (pair U b)) :=
  ∀ m z, KSReframe.normal b z → (x.a m).val z = F z

theorem chooseArrow (F : V → A) (p : KSDeck.reg F)
    (e : ∀ a z, KSReframe.normal b z → U.frame a z (F (KSDeck.shift a z))=F z) :
    ∃ x, realizes U b F x := by
  let c : Coef A := fun _ => ⟨F,p⟩
  have q : (pair U b).extendsAt c :=
    (extension U b c).mpr fun a _ z h => (e a.2 z h).symm
  obtain ⟨x,k⟩ := (pair U b).solve _ q
  exact ⟨x,fun _ _ _ => by rw [k]⟩

theorem detected {F : V → A} {x : Arrow (pair U b)}
    (p : realizes U b F x) (n : F 0 ≠ 0) : (pair U b).nonzero x.a := by
  rintro ⟨v,w,e⟩
  have q : ideal (equations b) x.a := ⟨v,w,e.symm⟩
  have h : KSReframe.normal b 0 := by cases b <;> exact ⟨rfl,rfl⟩
  exact n ((p 0 0 h).symm.trans ((fullIdeal _ _).mp q 0 0 h))

end
end KSUnary