import KSFullActiveProjection

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

open KSUnary (first second)
open KSHomotopy (oneStep lower)
variable (p : V) (b : Bool)

def current := (KSGerm.X (first b),KSGerm.X (second b))

theorem localD {m : Period} (h : m ∈ labels p b) :
    one m (singlePair p b) = current b :=
  KSUniform.normal _ _ _ h

theorem localReg : Regular (current b) KSGerm.R :=
  KSGerm.regularPair _ _ (KSUnary.differs b)

theorem away (e : ¬(labels p b).Nonempty) {M : Type} [AddCommGroup M] [Module (R Period) M]
    (x : Box M) (h : D (singlePair p b) x=0) :
    ∃ t, D (singlePair p b) t=x := by
  obtain ⟨a,c,r⟩ := oneInverse p b (id:Period → Period)
  have k := oneStep (singlePair p b) (KSUniform.e (labels p b)) a c r x
  rw [h,map_zero,add_zero,Set.not_nonempty_iff_eq_empty.mp e,empty,zero_smul,sub_zero] at k
  exact ⟨_,k⟩

theorem oneLift {m : Period} (h : m ∈ labels p b)
    (x : Box (R Period)) (k : D (singlePair p b) x=0) :
    ∃ y, x = D (singlePair p b) y + bottom (inject m (proj m (x 3))) := by
  obtain ⟨a,c,r⟩ := oneInverse p b (id:Period → Period)
  have u := oneStep (singlePair p b) (e (labels p b)) a c r x
  rw [k,map_zero,add_zero,singleIf _ _ h,←round] at u
  have v := congrArg (once (pull m)) k
  rw [pullD,map_zero,localD _ _ h] at v
  obtain ⟨t,s⟩ := KSKoszul.normal (localReg b) (once (pull m) x) v
  have e₀ := congrArg (once (push m)) s
  rw [map_add,←localD _ _ h,pushD,onceBottom] at e₀
  refine ⟨lower a c x + once (push m) t,?_⟩
  rw [plusD,u,e₀]
  rw [show push m (once (pull m) x 3) = inject m (proj m (x 3)) from rfl,
    add_assoc,sub_add_cancel]

end
end KSActive