import MiddleReturnModel

namespace MiddleReturn

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V] [Module K V]

theorem tested {A : Module.End K V} (h : Model A) (x : V) (hx : A x = 0) :
    x = 0 := by
  cases h with
  | scalar D hD act =>
    exact scalar_ker x hD ((act x).symm.trans hx)
  | pairing D hD b sep act =>
    apply diagonal_ker b x sep hD
    intro y
    rw [← act,hx,map_zero,LinearMap.zero_apply]
  | rank_one D hD l e pos act =>
    exact perturbed_ker l x e hD pos ((act x).symm.trans hx)
  | transpose B g hs sep D hD l e pos act =>
    refine dual_ker B A g hs sep ?_ x hx
    intro y hy
    exact perturbed_ker l y e hD pos ((act y).symm.trans hy)
  | surface D u hD hu q b l f a hl hf hh hneg sym act form =>
    have hz : ∀ w, b x w = 0 := by
      intro w
      rw [← act,hx,map_zero,LinearMap.zero_apply]
    exact surface_ker l f q b a x hD hu hl hf hh hneg form hz
      (fun w => (sym w x).trans (hz w))

end MiddleReturn
