import HalfGenerate

namespace HalfSquare

variable {V : Type*} [AddCommGroup V] {L : Form V} {d : ℤ}

def binary (a b : ℤ) := a*b - a^2 - b^2

structure Pattern (L : Form V) (d : ℤ) where
  first : V →ₗ[ℤ] ℤ
  second : V →ₗ[ℤ] ℤ
  decomp : ∀ w, ∃ j : ℤ, L.q w = d * binary (first w) (second w) + 2*d*j
  even : 2 ∣ d
  nz : d ≠ 0

lemma binary_even {x y : ℤ} (h : 2 ∣ binary x y) : 2 ∣ x ∧ 2 ∣ y := by
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  have h0 : binary x y % 2 = 0 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;>
    simp [binary,sq,Int.sub_emod,Int.mul_emod,hx,hy] at h0
  omega

lemma Pattern.qdiv (p : Pattern L d) (x : V) : d ∣ L.q x := by
  obtain ⟨t,ht⟩ := p.decomp x
  exact ⟨binary (p.first x) (p.second x) + 2*t, by rw [ht]; ring⟩

lemma Pattern.bdiv (p : Pattern L d) (x y : V) : d ∣ L.b x y := by
  rw [show L.b x y = L.q (x+y) - L.q x - L.q y by rw [L.polar];ring]
  exact Int.dvd_sub (Int.dvd_sub (p.qdiv _) (p.qdiv _)) (p.qdiv _)

lemma Pattern.radical (p : Pattern L d) {x : V} (hx : 2*d ∣ L.q x)
    (y : V) : 2*d ∣ L.b x y := by
  obtain ⟨t,ht⟩ := p.decomp x
  obtain ⟨s,hs⟩ := p.decomp y
  obtain ⟨u,hu⟩ := p.decomp (x+y)
  obtain ⟨r,hr⟩ := hx
  have hb : 2 ∣ binary (p.first x) (p.second x) := by
    refine ⟨r-t,mul_left_cancel₀ p.nz ?_⟩
    linarith
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := binary_even hb
  rw [L.polar,map_add,map_add,hi,hj,ht,hs] at hu
  rw [hi,hj] at hu
  refine ⟨u-s-t + i*(p.second y-2*p.first y) + j*(p.first y-2*p.second y),?_⟩
  unfold binary at hu
  linarith

lemma Pattern.first_div (p : Pattern L d) {D W : Ext V}
    (hD : marked L D) (hDW : pairing L D W = 0) : d ∣ W.1 := by
  obtain ⟨hd,_,u,hu⟩ := hD
  simp only [square,hu,L.times] at hd
  simp only [pairing,hu,map_smul,LinearMap.smul_apply,smul_eq_mul] at hDW
  have hx : L.b u W.2 = D.1*W.1 := by linarith
  rw [show W.1 = L.b u W.2 * D.1 - L.q u * (4*W.1) by
    rw [hx]; linarith [congrArg (fun t : ℤ => t * W.1) hd]]
  exact Int.dvd_sub (dvd_mul_of_dvd_left (p.bdiv _ _) _)
    (dvd_mul_of_dvd_left (p.qdiv _) _)

theorem Pattern.barrier (p : Pattern L d) {D W : Ext V}
    (hD : marked L D) (hDW : pairing L D W = 0) (hW : square L W = 0) :
    ∀ Z, 2*d ∣ pairing L W Z := by
  obtain ⟨a,ha⟩ := p.first_div hD hDW
  obtain ⟨c,hc⟩ := p.even
  have hq : 2*d ∣ L.q W.2 := by
    refine ⟨c*a^2,?_⟩
    rw [show L.q W.2 = W.1^2 from sub_eq_zero.mp hW,ha,hc]
    ring
  intro Z
  unfold pairing
  refine Int.dvd_sub (p.radical hq _) ?_
  exact ⟨a*Z.1,by rw [ha];ring⟩

end HalfSquare
