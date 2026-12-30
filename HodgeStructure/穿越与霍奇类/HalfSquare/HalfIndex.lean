import HalfGap

namespace HalfSquare

lemma even_pair (u k : ℤ) (hk : k % 2 = 1) : 2 ∣ u*(u-k) := by
  apply Int.dvd_of_emod_eq_zero
  rcases Int.emod_two_eq_zero_or_one u with hu | hu <;>
    simp [Int.mul_emod,Int.sub_emod,hk,hu]

lemma odd_sq (k : ℤ) (hk : k % 2 = 1) : 8 ∣ k^2-1 := by
  obtain ⟨t,ht⟩ : 2 ∣ k-1 := by omega
  obtain ⟨r,hr⟩ := even_pair t (-1) (by decide)
  refine ⟨r,?_⟩
  rw [show k = 2*t+1 by omega]
  linarith

/-- u=(v,z), 2a=(d,z), k is the shifted end entry of the characteristic root. -/
theorem integral_pairing (u a j k l : ℤ) (hk : k % 2 = 1) :
    8 ∣ (4*u^2 - 8*a*u - 4*j*a^2) +
        (8*l*u - 4*k*u - 8*l*a - 4*j*k*a) := by
  obtain ⟨x,hx⟩ := even_pair u k hk
  obtain ⟨y,hy⟩ := even_pair a (-k) (by omega)
  refine ⟨x - a*u + l*u - l*a - j*y,?_⟩
  linarith [congrArg (fun b : ℤ => j*b) hy]

theorem integral_top (j k l : ℤ) (hk : k % 2 = 1) :
    8 ∣ 4*l^2 - 4*k*l - j*k^2 + j := by
  obtain ⟨x,hx⟩ := even_pair l k hk
  obtain ⟨y,hy⟩ := odd_sq k hk
  refine ⟨x - j*y,?_⟩
  linarith [congrArg (fun b : ℤ => j*b) hy]

theorem indices (j k l : ℤ) (hk : k % 2 = 1) :
    (∀ u a : ℤ, 8 ∣ (4*u^2 - 8*a*u - 4*j*a^2) +
                       (8*l*u - 4*k*u - 8*l*a - 4*j*k*a)) ∧
       8 ∣ 4*l^2 - 4*k*l - j*k^2 + j :=
  ⟨fun u a => integral_pairing u a j k l hk, integral_top j k l hk⟩

/-- a=(U,W), q=Q(U), w=Q(W), r_U=m*r, r_W=m*t. -/
def twice (a d q w m r t : ℤ) : ℤ :=
  (a-d*m*t)*(d-2*m*r-a+d*m*t) +
    (d^2*w-a^2)*(q-d*m*r+m^2*r^2)

lemma translate (a d q w m r t : ℤ) (hd : d^2 = 1 + 4*q) :
    m ∣ twice a d q w m r t -
         ((a+q*w) + a*(d-1) - a^2*(1+q) + 4*q^2*w) := by
  refine ⟨-2*r*a + 2*a*d*t - d^2*t + 2*m*r*d*t - d^2*m*t^2 +
            (d^2*w-a^2)*(-d*r +m*r^2),?_⟩
  unfold twice
  linarith [congrArg (fun z : ℤ => z*w*q) hd]

lemma read_mod (a d q w m r t b K : ℤ)
    (hd : d^2 = 1+4*q) (hu : d % 4 = 1)
    (hq : 2 ∣ q) (ha : b ∣ a) (hb : b ∣ 4)
    (h4 : K ∣ 16) (hs : K ∣ b^2) (hm : K ∣ m) :
    K ∣ twice a d q w m r t - (a+q*w) := by
  have h1 := dvd_trans hm (translate a d q w m r t hd)
  have h2 : b^2 ∣ a*(d-1) - a^2*(1+q) := by
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := dvd_trans hb (show 4 ∣ d-1 by omega)
    refine ⟨i*j-i^2*(1+q),?_⟩
    rw [hi,hj]
    ring
  have h3 : 16 ∣ 4*q^2*w := by
    obtain ⟨i,hi⟩ := hq
    exact ⟨i^2*w,by rw [hi];ring⟩
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj⟩ := dvd_trans hs h2
  obtain ⟨l,hl⟩ := dvd_trans h4 h3
  exact ⟨i+j+l,by linarith⟩

theorem sharp (a d q w m r t k c : ℤ)
    (hd : d^2 = 1+4*q) (hu : d % 4 = 1) (hq : 2 ∣ q) (hw : 2 ∣ w)
    (hk : k = 1 ∨ k = 2 ∨ k = 4) (hm : 4*k ∣ m)
    (hf : (a+q*w) % (4*k) = 2*k)
    (hc : 2*c = twice a d q w m r t) :
    c % (2*k) = k := by
  obtain ⟨i,hi⟩ := hq
  obtain ⟨j,hj⟩ := hw
  have hw4 : 4 ∣ q*w := ⟨i*j,by rw [hi,hj];ring⟩
  have hv := read_mod a d q w m r t
  rcases hk with rfl | rfl | rfl
  · have hz := hv 2 (4*1) hd hu ⟨i,hi⟩ (by omega) (by decide)
      (by decide) (by decide) hm
    omega
  · have hz := hv 4 (4*2) hd hu ⟨i,hi⟩ (by omega) (by decide)
      (by decide) (by decide) hm
    omega
  · have hz := hv 4 (4*4) hd hu ⟨i,hi⟩ (by omega) (by decide)
      (by decide) (by decide) hm
    omega

end HalfSquare
