import NodeMaps

namespace NodalTransfer

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [AddCommGroup M]
  [Module R W] [Module R M]
  (q : W →ₗ[R] M) (u : W →ₗ[R] W)
  (flat : ∀ x, q (u (u x)) = q (u x))
include flat

theorem edge_hit (lift : ∀ y, ∃ v, q v=0 ∧ q (u v)=y) :
    Function.Surjective (edge q u) := by
  rintro ⟨a,b⟩
  obtain ⟨x,hx,px⟩ := lift a
  obtain ⟨y,_,py⟩ := lift b
  refine ⟨u y + u x - x,?_⟩
  simp only [edge,map_sub,map_add,flat,hx,px,py,Prod.mk.injEq]
  constructor <;> module

theorem dual_kernel (t s : R) (x : W) :
    q (dual t s u x).1 = q (loc s u x) ∧ q (dual t s u x).2=0 := by
  simp only [dual,loc,left,map_sub,map_smul,map_add,flat,sub_self,smul_zero,sub_zero]
  simp



theorem raw_kernel (t s : R) (ts : t*s = 1) (v : W × W) (hv : q v.1=0) :
    q (loc s u (raw t u v))=0 := by
  have h : s*t=1 := by rw [mul_comm,ts]
  change q (loc s u (loc t u v.1 + _)) = 0
  have add (x y : W) : loc s u (x+y)=loc s u x+loc s u y := by
    simp only [loc,map_add]; module
  rw [add,loc_mul s t h]
  simp [loc,left,map_sub,map_smul,map_add,flat,hv]

theorem conductor (t s : R) (ts : t*s=1) (x : W) :
    q (loc s u x)=0 ↔ ∃ v : W × W, (q v.1=0 ∧ q v.2=0) ∧ raw t u v=x := by
  constructor
  · intro hx
    obtain ⟨a,b⟩ := dual_kernel q u flat t s x
    exact ⟨dual t s u x,⟨a.trans hx,b⟩,raw_dual t s ts u x⟩
  · rintro ⟨v,⟨hv,_⟩,rfl⟩
    exact raw_kernel q u flat t s ts v hv

end NodalTransfer
