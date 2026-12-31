import SliceGroupCross

noncomputable section
namespace SliceGroup
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {B : LinearMap.BilinForm K E} {s : K}

variable {L : Submodule K (E →ₗ[K] E)} {V R : Submodule K E}
variable (hs : s*s=1) (hb : ∀ x y, B x y = s * B y x)
variable (orth : ∀ v ∈ V, ∀ a ∈ R, B v a = 0)
  (unitPair : ∃ v ∈ V, ∃ w ∈ V, B v w = 1)
  (inside : ∀ v ∈ V, ∀ w ∈ V, cross B s v w ∈ L)
  (mix : ∀ v ∈ V, ∀ a ∈ R, cross B s v a ∈ L)
  (closed : ∀ X ∈ L, ∀ Y ∈ L, bracket X Y ∈ L)

include hs hb in
theorem cross_bracket {v a w b : E} (e : B v w = 1) (ha : B a w = 0) (hv : B v b = 0) :
    bracket (cross B s v a) (cross B s w b) =
      cross B s a b + (-s * B a b) • cross B s w v := by
  rw [cross_derivation (is_skew hs hb v a),apply_cross,apply_cross,e,ha,hv]
  simp only [zero_smul,smul_zero,sub_zero,one_smul,zero_sub,smul_smul,← neg_smul,
    right_scalar,neg_mul]

include hs hb orth unitPair inside mix closed in
theorem recover (a : E) (ha : a ∈ R) (b : E) (hb' : b ∈ R) : cross B s a b ∈ L := by
  obtain ⟨v,hv,w,hw,e⟩ := unitPair
  have h' : B a w = 0 := by rw [hb,orth w hw a ha,mul_zero]
  have h := closed _ (mix v hv a ha) _ (mix w hw b hb')
  rw [cross_bracket hs hb e h' (orth v hv b hb')] at h
  have z := L.sub_mem h (L.smul_mem (-s * B a b) (inside w hw v hv))
  rwa [add_sub_cancel_right] at z

include hs in
theorem swap (x y : E) : cross B s x y = (-s) • cross B s y x := by
  ext z
  rw [LinearMap.smul_apply,apply_cross,apply_cross,neg_smul,smul_sub,smul_smul s s,hs,one_smul,neg_sub]

theorem expand (v a w b : E) :
    cross B s (v+a) (w+b) = cross B s v w + cross B s v b +
      cross B s a w + cross B s a b := by
  ext z
  simp only [apply_cross,map_add,LinearMap.add_apply]
  module

include hs hb orth unitPair inside mix closed in
theorem join_blocks (x : E) (hx : x ∈ V ⊔ R) (y : E) (hy : y ∈ V ⊔ R) :
    cross B s x y ∈ L := by
  obtain ⟨v,hv,a,ha,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨w,hw,b,hb',rfl⟩ := Submodule.mem_sup.mp hy
  rw [expand, swap hs a w]
  exact L.add_mem (L.add_mem (L.add_mem (inside v hv w hw) (mix v hv b hb'))
    (L.smul_mem _ (mix w hw a ha))) (recover hs hb orth unitPair inside mix closed a ha b hb')

end SliceGroup
