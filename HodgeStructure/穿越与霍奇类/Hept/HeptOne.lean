import HeptReduce

namespace Heptad
open Polynomial
noncomputable section

def short (t : ℤ) := -2 ≤ t ∧ t ≤ 2

set_option maxHeartbeats 1200000 in
theorem no_short {a b c d e f : ℤ}
    (ha : short a) (hb : short b) (hc : short c)
    (hd : short d) (he : short e) (hf : short f)
    (ht : ok (triple a b c) (triple d e f) 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  obtain ⟨r,s,t⟩ := readings ht
  have h1 : a - 10*b - 17*c + 9*d = 0 := by
    have z : 42 * (a - 10*b - 17*c + 9*d) = 0 := by
      linear_combination 47*r + 43*s - 25*t
    omega
  have h2 : 17*a + b - 10*c + 9*e = 0 := by
    have z : 42 * (17*a + b - 10*c + 9*e) = 0 := by
      linear_combination 25*r + 47*s + 43*t
    omega
  have h3 : 10*a + 17*b + c + 9*f = 0 := by
    have z : 42 * (10*a + 17*b + c + 9*f) = 0 := by
      linear_combination -43*r + 25*s + 47*t
    omega
  clear r s t
  have hn : (9:ℤ) ∣ a-b+c := ⟨b+2*c-d,by omega⟩
  unfold short at ha hb hc hd he hf
  have hb' : b = a+c := by omega
  have hd' : d = a+3*c := by omega
  have he' : e = -2*a+c := by omega
  have hf' : f = -3*a-2*c := by omega
  have hu : 7*c = 2*d+e := by omega
  have hc' : c=0 := by omega
  omega

def one (t : ℤ) := -1 ≤ t ∧ t ≤ 1

theorem minus_short {x y : ℤ} (hx : one x) (hy : one y) : short (x-y) := by
  unfold one at hx hy
  unfold short
  omega

theorem sub_triple (a b c i j k : ℤ) :
    triple a b c - triple i j k = triple (a-i) (b-j) (c-k) := by
  unfold triple
  simp only [map_sub]
  ring

theorem one_copy {a b c d e f i j k : ℤ}
    (ha : one a) (hb : one b) (hc : one c)
    (hd : one d) (he : one e) (hf : one f)
    (hi : one i) (hj : one j) (hk : one k) :
    ok (triple a b c) (triple d e f) (triple i j k) ↔
      a=i ∧ b=j ∧ c=k ∧ d=i ∧ e=j ∧ f=k := by
  constructor
  · intro h
    have h0 := remove_last h
    rw [sub_triple, sub_triple] at h0
    have h1 := no_short (minus_short ha hi) (minus_short hb hj)
      (minus_short hc hk) (minus_short hd hi) (minus_short he hj) (minus_short hf hk) h0
    omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact diagonal _

end
end Heptad
