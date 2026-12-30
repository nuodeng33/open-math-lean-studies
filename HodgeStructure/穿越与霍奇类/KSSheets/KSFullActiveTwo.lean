import KSFullActiveBounds

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

open KSHomotopy (twoStep two)
variable (p : V)

theorem far (s : ¬(both p).Nonempty) {M : Type} [AddCommGroup M] [Module (R Γ) M]
    (x : Both M) (h : product (f p) (g p) x=0) :
    ∃ t, product (f p) (g p) t=x := by
  obtain ⟨a,b,c,d,r⟩ := twoInverse p
  have k := twoStep (f p) (g p) (e (both p)) a b c d r x
  rw [h,map_zero,add_zero,Set.not_nonempty_iff_eq_empty.mp s,empty,zero_smul,sub_zero] at k
  exact ⟨_,k⟩

theorem near {m : Γ} (h : m ∈ both p) (x : Both (R Γ)) (k : product (f p) (g p) x=0) :
    (∃ y, product (f p) (g p) y=x) ↔
       KSKoszul.combined KSGerm.f KSGerm.g (proj m (x 3 3)) := by
  have a : one m (f p) = KSGerm.f := (normalized _ h).1
  have b : one m (g p) = KSGerm.g := (normalized _ h).2
  have o := congrArg (pairMap (pull m)) k
  rw [pullP,map_zero,a,b] at o
  have t := KSKoszul.measured KSGerm.sequence _ o
  change _ ↔ KSKoszul.combined _ _ (pairMap (pull m) x 3 3)
  rw [←t,←a,←b]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨pairMap (pull m) u,(pullP _ _ _ _).symm⟩
  rintro ⟨u,v⟩
  have s := congrArg (pairMap (push m)) v
  rw [pushP,pairRound] at s
  obtain ⟨l,r,c,d,q⟩ := twoInverse p
  have z := twoStep (f p) (g p) _ l r c d q x
  rw [k,map_zero,add_zero,bothIf _ h] at z
  exact ⟨two l r c d x + pairMap (push m) u,by rw [productAdd,z,s,sub_add_cancel]⟩

end
end KSActive