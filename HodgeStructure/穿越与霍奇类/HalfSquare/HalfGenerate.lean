import HalfModel

namespace HalfSquare

variable {V : Type*} [AddCommGroup V] {L : Form V}
  {U : Submodule ℤ ℤ} {d : ℤ} {e f x y : V}

structure Data (L : Form V) (d : ℤ) (e f x y : V) : Prop where
  qe : L.q e = 0
  qf : L.q f = 0
  ef : L.b e f = 2*d
  ex : L.b e x = 0
  fx : L.b f x = 0
  ey : L.b e y = 0
  fy : L.b f y = 0
  qx : ∃ i, L.q x + 2*d*i = d*(d-1)
  xy : ∃ j, L.b x y = d*(1+2*j)
  qy : 2 ∣ L.q y

lemma Data.pick (z : Data L d e f x y) :
    ∃ u j, L.q u = d*(d-1) ∧ L.b u y = d*(1+2*j) := by
  obtain ⟨i,hi⟩ := z.qx
  obtain ⟨j,hj⟩ := z.xy
  refine ⟨i • e + f + x,j,?_,?_⟩
  · simp only [L.polar,L.times,z.qe,z.qf,map_add,LinearMap.add_apply,
      map_smul,LinearMap.smul_apply,smul_eq_mul,z.ef,z.ex,z.fx]
    linarith
  · simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,z.ey,z.fy,hj,mul_zero,zero_add]

lemma multiple_mem {k : ℤ} (h : k ∈ U) (a : ℤ) : a*k ∈ U :=
  U.smul_mem a h

theorem Supports.plane (s : Supports L U) (he : L.q e = 0)
    (hef : L.b e f = 2*d) : d ∈ U := by
  have hp := s.value e f 1 (d*(1-2*d)) (by rw [he];ring)
    (by decide) (by rw [hef];ring)
  have hn := s.value e f (-1) (d*(-1-2*d)) (by rw [he];ring)
    (by decide) (by rw [hef];ring)
  convert U.add_mem hp (multiple_mem (U.sub_mem hp hn) d) using 1
  ring

def multiplier (d j q : ℤ) :=
  (1+2*j)*(2*d-1-d*(1+2*j)) +
    ((2*d-1)^2*q - (d*(1+2*j))^2) * (d-1)

lemma multiplier_odd (d j q : ℤ) (hd : 2 ∣ d) (hq : 2 ∣ q) :
    multiplier d j q % 2 = 1 := by
  obtain ⟨d,rfl⟩ := hd
  obtain ⟨q,rfl⟩ := hq
  unfold multiplier
  simp [sq,Int.mul_emod,Int.add_emod,Int.sub_emod]

lemma Supports.third (s : Supports L U) {u : V} (k j : ℤ)
    (hu : L.q u = (2*k)*(2*k-1)) (huy : L.b u y = (2*k)*(1+2*j)) :
    k * multiplier (2*k) j (L.q y) ∈ U := by
  exact s.value u y (2*(2*k)-1) _ (by rw [hu];ring) (by omega)
    (by rw [huy];unfold multiplier;ring)

theorem Supports.half (s : Supports L U) {k : ℤ} (z : Data L (2*k) e f x y) :
    k ∈ U := by
  have hd := s.plane z.qe z.ef
  obtain ⟨u,j,hu,he⟩ := z.pick
  have h3 := s.third k j hu he
  have ho := multiplier_odd (2*k) j (L.q y) (dvd_mul_right 2 k) z.qy
  obtain ⟨t,ht⟩ : 2 ∣ multiplier (2*k) j (L.q y) - 1 := by omega
  convert U.sub_mem h3 (multiple_mem hd t) using 1
  rw [show multiplier (2*k) j (L.q y) = 2*t+1 by omega]
  ring

theorem Supports.unit (s : Supports L U) (z : Data L 2 e f x y) :
    ∀ k : ℤ, k ∈ U := by
  have h := s.half (k := 1) z
  intro k
  simpa only [mul_one] using multiple_mem h k

end HalfSquare
