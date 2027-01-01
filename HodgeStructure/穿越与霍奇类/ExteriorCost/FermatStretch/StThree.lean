import StEdge

namespace FermatStretch

variable {R : Type*} [CommRing R]

theorem weighted (z : Edge R) (p : (3:R)^2 ∣ z.LR) (q : (3:R)^2 ∣ z.RL) :
    (3:R)^2 ∣ cross z := by
  obtain ⟨a,ha⟩ := p
  obtain ⟨b,hb⟩ := q
  refine ⟨z.dL*a+z.dR*b,?_⟩
  rw [cross,ha,hb]
  ring

theorem all_edges (zs : List (Edge R))
    (p : ∀ z ∈ zs, (3:R)^2 ∣ z.LR)
    (q : ∀ z ∈ zs, (3:R)^2 ∣ z.RL) :
    (3:R)^2 ∣ accum cross zs := by
  induction zs with
  | nil => exact ⟨0, by simp [accum]⟩
  | cons z zs ih =>
    have hp := weighted z (p z (by simp)) (q z (by simp))
    have hq := ih (fun x t => p x (List.mem_cons_of_mem z t))
                   (fun x t => q x (List.mem_cons_of_mem z t))
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, by rw [accum,ha,hb,mul_add]⟩

theorem at_three (zs : List (Edge R)) (aa bx cba t : R)
    (h : ∀ z ∈ zs, (21:R)=z.dL+z.dR)
    (p : 2*21*aa + 2*cba + accum edgeP zs = 0)
    (q : 2*21*bx + 2*cba + accum edgeQ zs = 0)
    (u : 2*t=2*aa+2*bx+accum edgeM zs)
    (can : ∀ a b : R, 6*a=6*b → a=b)
    (v : (3:R) ∣ bx)
    (l : ∀ z ∈ zs, (3:R)^2 ∣ z.LR)
    (r : ∀ z ∈ zs, (3:R)^2 ∣ z.RL) :
    (3:R) ∣ t := by
  obtain ⟨a,ha⟩ := all_edges zs l r
  obtain ⟨b,hb⟩ := v
  have e := elimination zs 21 aa bx cba t h p q u
  rw [ha,hb] at e
  refine ⟨14*b+a-2*t,can _ _ ?_⟩
  calc
    6*t = 2*(21*t)-36*t := by ring
    _ = _ := by rw [e]; ring

end FermatStretch
