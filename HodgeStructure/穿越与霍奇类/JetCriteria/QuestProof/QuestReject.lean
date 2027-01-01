import QuestFilter

namespace Quest

theorem unpaid {n : Nat} (hn : n ∈ first++second) {q x y z a b : Nat}
    (hq : q=2 ∨ q=5) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z<114)
    (hab : a ≤ b) (hb : b<114*q) (ha' : a%q≠0) (hb' : b%q≠0)
    (hs : (q*(x+y+z)+a+b)%(114*q) = 0)
    (hp : ∀ f : Nat, 4*(debit f n - J f x - J f y - J f z) =
      scaled q f a + scaled q f b) :
    ∃ s, violates (114*q) (q*x) (q*y) (q*z) a b s = true := by
  obtain ⟨f,hf⟩ := separator hn
  have hx := hf.1 x (by omega)
  have hy := hf.1 y (by omega)
  have hz' := hf.1 z hz
  have ha := scaleLimit f n hf (q:=q) a
  have hb'' := scaleLimit f n hf (q:=q) b
  have low := hf.2.1
  have eq := hp f
  obtain ⟨t,ht,htf,htp⟩ := hf.2.2 (by omega)
  obtain ⟨lo,hi⟩ := members ht q hq
  rw [htf] at lo hi
  exact collapse ht hq hxy hyz hab
    (lo x (by omega) (by omega)) (lo y (by omega) (by omega)) (lo z hz (by omega))
    (hi a (by omega) ha' (by omega)) (hi b hb hb' (by omega)) hs (by rw [htp];exact hp probe)

theorem saturate (a b c d e k τ : Int) (hk : 0 < k) (hτ : 16384 ≤ τ)
    (ha : a ≤ 4096*k) (hb : b ≤ 4096*k) (hc : c ≤ 4096*k)
    (hd : d ≤ 2048*k) (he : e ≤ 2048*k) (hs : a+b+c+d+e = τ*k) :
    τ = 16384 ∧ a=4096*k ∧ b=4096*k ∧ c=4096*k ∧ d=2048*k ∧ e=2048*k := by
  have hle : τ ≤ 16384 := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_lt_mul_of_pos_right h hk
    omega
  have h : τ = 16384 := by omega
  rw [h] at hs
  omega

theorem exterior {q x y z a b : Nat}
    (i j k : Fin 19) (hij : i.val ≤ j.val)
    (w₁ w₂ w₃ w₄ r : Nat) (hr : r=1 ∨ r=2)
    (h₁ : w₁ = 1+6*i.val) (h₂ : w₂ = 1+6*j.val) (h₃ : w₃ = r+6*k.val)
    (h₄ : w₄ = close 114 6 w₁ w₂ w₃)
    (order : (r=1 → w₂ ≤ w₃) ∧ (r≠1 → w₃ ≤ w₄))
    (ok : ∀ t, violates 114 6 w₁ w₂ w₃ w₄ t = false)
    (hq : q=2 ∨ q=5) (hxy : x ≤ y) (hyz : y ≤ z) (hz : z<114)
    (hab : a ≤ b) (hb : b<114*q) (ha' : a%q≠0) (hb' : b%q≠0)
    (hs : (q*(x+y+z)+a+b)%(114*q) = 0)
    (hp : ∀ f : Nat, 4*(total f-J f 6-J f w₁-J f w₂-J f w₃-J f w₄
        -J f x-J f y-J f z) = scaled q f a + scaled q f b) :
    ∃ s, violates (114*q) (q*x) (q*y) (q*z) a b s = true := by
  have h := normalized i j k hij _ _ _ _ _ hr h₁ h₂ h₃ h₄ order ok
  have hm : w₄ < 114 := by rw [h₄];exact Nat.mod_lt _ (by decide)
  apply unpaid h hq hxy hyz hz hab hb ha' hb' hs
  intro f
  rw [codeScore w₁ w₂ w₃ w₄ f (by omega) (by omega) (by omega) hm]
  exact hp f

end Quest
