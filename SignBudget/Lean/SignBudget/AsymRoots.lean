module

public import SignBudget.Model

@[expose] public section

/-!
# A real sign-changing root certificate for asymmetric endpoint contact

The (6,10) construction and the two scalar obstructions come from
Nima Sahraneshinsamani, MF-01, Theorem 3.2, version aab84c53 (2026).
Here the coordinate is y=(1+x)/2. We use the monic family
y⁶(y−1)¹⁰ + t G(y), where G(0)=0 and G'(y)=15 y⁵(y−1)⁹.
The signs are proved by a short exact interval certificate in Lean.
-/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000

open Set
noncomputable section
namespace SignBudget.Asymmetric

def a (t : ℝ) := (t-10)/4
def s6 (t : ℝ) := -(7*t^2+130*t-560)/56
def s5 (t : ℝ) := (91*t^3+780*t^2+6060*t-14560)/1456
def s4 (t : ℝ) := -5*(637*t^4+4004*t^3+13812*t^2+56672*t-81536)/81536
def s3 (t : ℝ) := (49049*t^5+250250*t^4+600380*t^3+1000120*t^2+
    2148160*t-1793792)/1793792
def s2 (t : ℝ) := -3*t*(4463459*t^5+19129110*t^4+34534500*t^3+33788040*t^2+
    19178880*t+6849024)/652940288
def s1 (t : ℝ) := t*(21042021*t^6+76516440*t^5+103423320*t^4+49764000*t^3-
    20908080*t^2-38304000*t-22830080)/1305880576
def s0 (t : ℝ) := -t*(1914823911*t^7+5891765880*t^6+5573928360*t^5-440600160*t^4-
    3757722000*t^3-1476470016*t^2+988467200*t+1278484480)/146258624512

def first (t : ℝ) :=
  1185367183*t^8+3048087042*t^7+1659313656*t^6-1824526704*t^5-
    1939633488*t^4+318004128*t^3+845477376*t^2+22364160*t-407027712

def e6 (t k : ℝ) := 1-5*t/2-2*s6 t*(s0 t+k/2)-2*s5 t*s1 t-2*s4 t*s2 t-(s3 t)^2
def e5 (t k : ℝ) := -2*s5 t*(s0 t+k/2)-2*s4 t*s1 t-2*s3 t*s2 t
def e4 (t k : ℝ) := -2*s4 t*(s0 t+k/2)-2*s3 t*s1 t-(s2 t)^2
def e3 (t k : ℝ) := -2*s3 t*(s0 t+k/2)-2*s2 t*s1 t

def u (t k : ℝ) := -e6 t k-(a t)^2*k
def v (t k : ℝ) := -e5 t k-a t*u t k

def second (t k : ℝ) :=
  4*k*(a t*(e4 t k+a t*v t k)-e3 t k)+a t*(u t k)^2-2*u t k*v t k

theorem first_root : ∃ t : ℝ, t ∈ Icc (3/4 : ℝ) (753/1000) ∧ first t = 0 := by
  have he : (0:ℝ) ∈ Icc (first (3/4)) (first (753/1000)) := by
    constructor <;> norm_num [first]
  exact intermediate_value_Icc (by norm_num : (3/4:ℝ) ≤ 753/1000)
    (show ContinuousOn first (Icc (3/4) (753/1000)) by unfold first;fun_prop) he

private theorem second_sign {t : ℝ} (ht : t ∈ Icc (3/4 : ℝ) (753/1000)) :
    0 < second t 0 ∧ second t 1 < 0 := by
  let x := t-3/4
  have hl : 0 ≤ x := sub_nonneg.mpr ht.1
  have hu : x ≤ 3/1000 := by unfold x;linarith [ht.2]
  have hp (j : ℕ) := pow_nonneg hl j
  have hn (j : ℕ) := pow_le_pow_left₀ hl hu j
  have he : t = x+3/4 := by unfold x;ring
  rw [he]
  constructor
  all_goals
    unfold second v u e3 e4 e5 e6 a s0 s1 s2 s3 s4 s5 s6
    ring_nf
    linarith only [hp 1,hn 1,hp 2,hn 2,hp 3,hn 3,hp 4,hn 4,hp 5,hn 5,hp 6,hn 6,hp 7,hn 7,hp 8,hn 8,hp 9,hn 9,hp 10,hn 10,hp 11,hn 11,hp 12,hn 12,hp 13,hn 13,hp 14,hn 14,hp 15,hn 15,hp 16,hn 16,hp 17,hn 17,hp 18,hn 18,hp 19,hn 19,hp 20,hn 20,hp 21,hn 21]

theorem bounded_roots :
    ∃ t k : ℝ, t ∈ Icc (3/4 : ℝ) (753/1000) ∧ first t = 0 ∧ 0 < k ∧ second t k = 0 := by
  obtain ⟨t,ht,hf⟩ := first_root
  obtain ⟨hl,hu⟩ := second_sign ht
  have hc : ContinuousOn (second t) (Icc 0 1) := by
    unfold second v u e3 e4 e5 e6
    fun_prop
  obtain ⟨k,hk,he⟩ := intermediate_value_Icc' (zero_le_one : (0:ℝ) ≤ 1) hc
    (show (0:ℝ) ∈ Icc (second t 1) (second t 0) from ⟨hu.le,hl.le⟩)
  refine ⟨t,k,ht,hf,hk.1.lt_of_ne ?_,he⟩
  intro e
  rw [←e] at he
  exact hl.ne' he

theorem roots : ∃ t k : ℝ, 0 < t ∧ first t = 0 ∧ 0 < k ∧ second t k = 0 := by
  obtain ⟨t,k,ht,hf,hk,hs⟩ := bounded_roots
  exact ⟨t,k,by linarith [ht.1],hf,hk,hs⟩

end SignBudget.Asymmetric
