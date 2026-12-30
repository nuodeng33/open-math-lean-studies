import KSFullCrossing

namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
   {f g : R × R}

theorem combinedSub {x y : M} (h : combined f g x) (k : combined f g y) :
    combined f g (x-y) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  obtain ⟨e,i,j,t,rfl⟩ := k
  exact ⟨a-e,b-i,c-j,d-t,by simp only [smul_sub]; abel⟩

theorem combinedAdd {x y : M} (h : combined f g x) (k : combined f g y) :
    combined f g (x+y) := by
  obtain ⟨a,b,c,d,rfl⟩ := h
  obtain ⟨e,i,j,t,rfl⟩ := k
  exact ⟨a+e,b+i,c+j,d+t,by simp only [smul_add]; abel⟩

theorem combinedZero (f g : R × R) : combined f g (0 : M) :=
  ⟨0,0,0,0,by simp⟩

theorem productImage (f g : R × R) (H : Both M) :
    combined f g (product f g H 3 3) := by
  refine ⟨H 1 3,H 2 3,H 3 1,H 3 2,?_⟩
  change f.1 • H 1 3 + f.2 • H 2 3 - (-(g.1 • H 3 1) - g.2 • H 3 2) = _
  abel

theorem measured (h : Sequence f g M) (H : Both M) (hc : product f g H = 0) :
    (∃ B : Both M, product f g B = H) ↔ combined f g (H 3 3) := by
  constructor
  · rintro ⟨B,rfl⟩
    exact productImage _ _ _
  intro z
  obtain ⟨A,t,r⟩ := fromCycle h H hc
  have t0 : combined f g t := by
    have e : H 3 3 = product f g A 3 3 + t := congrFun (congrFun r 3) 3
    simpa [e] using combinedSub z (productImage f g A)
  obtain ⟨B,k⟩ := (residue f g t).mpr t0
  exact ⟨A+B,by rw [productAdd,k,←r]⟩

theorem measuredHom (h : Sequence f g M) (H : Both M) (hc : homD f g H = 0) :
    (∃ B : Both M, homD f g B = H) ↔ combined f g (H 0 3) := by
  change _ ↔ combined f g (dualize H 3 3)
  rw [←measured h (dualize H) (by rw [←matching,hc,zeroDualize])]
  constructor
  · rintro ⟨B,rfl⟩
    exact ⟨dualize B,(matching f g B).symm⟩
  · rintro ⟨B,e⟩
    exact ⟨restore B,by rw [←restoreChain,e,roundTrip]⟩

variable {N : Type*} [AddCommGroup N] [Module R N]

theorem exactBySupport (h : Sequence f g (M →ₗ[R] N)) (A : Box M →ₗ[R] Box N)
    (hc : ∀ x, deriv f g A x = 0) :
    (∃ B : Box M →ₗ[R] Box N, ∀ x, deriv f g B x = A x) ↔
     combined f g (view A 0 3) := by
  have v : homD f g (view A) = 0 := by
    apply runZero
    intro x
    rw [actionsDifferential,assembleView,hc]
  rw [←measuredHom h _ v]
  constructor
  · rintro ⟨B,q⟩
    have e : assemble (homD f g (view B)) = A := by
      apply LinearMap.ext
      intro x
      rw [actionsDifferential,assembleView,q]
    exact ⟨view B,by simpa only [viewAssemble] using congrArg view e⟩
  · rintro ⟨B,e⟩
    exact ⟨assemble B,fun x => by rw [←actionsDifferential,e,assembleView]⟩

theorem lowerExact (h : Sequence f g (M →ₗ[R] N)) (A : Box M →ₗ[R] Box N)
    (hc : ∀ x, deriv f g A x = 0) (hz : ∀ m, A (insertAt R 0 m) 3 = 0) :
    ∃ B : Box M →ₗ[R] Box N, ∀ x, deriv f g B x = A x := by
  have z : view A 0 3 = 0 := LinearMap.ext hz
  rw [exactBySupport h A hc,z]
  exact combinedZero _ _

theorem compareLifts (f g : R × R) (P Q : M →ₗ[R] N) :
    (∃ B : Box M →ₗ[R] Box N, deriv f g B = top P - top Q) ↔ combined f g (P-Q) := by
  have e : top P - top Q = top (P-Q) := by
    funext x
    rw [Pi.sub_apply,top,top,top,LinearMap.sub_apply,bsub]
  rw [e,allBoundaries]

end KSKoszul
