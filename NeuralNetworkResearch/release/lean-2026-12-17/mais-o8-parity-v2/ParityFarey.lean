import ParityClip
namespace MAIS.CoinLine.Parity.DownCheck

theorem cross {l r s : Fr} (h : jump l r) (hl : l.1*s.2 < s.1*l.2)
    (hn : s.1 ≤ 414) : r.1*s.2 ≤ s.1*r.2 := by
  by_contra! hr
  have h1 := Nat.mul_le_mul_left r.1 (show l.1*s.2 + 1 ≤ s.1*l.2 from hl)
  have h2 := Nat.mul_le_mul_left l.1 (show s.1*r.2 + 1 ≤ r.1*s.2 from hr)
  have h3 := congrArg (fun x => s.1*x) h.1
  dsimp only at h3
  linarith [h.2]

theorem avoid {l r s : Fr} (hh : safe l r) (hl : 0 < l.2) (hr : 0 < r.2)
    (hs : 0 < s.2) (hl' : l.1*s.2 ≤ s.1*l.2) (hr' : s.1*r.2 ≤ r.1*s.2)
    (he : lo s = hi s) : False := by
  have h (p : Bool) :
      total r p 414 * l.2 ≤ total l (!p) 414 * r.2 := by
    have e : total s p 414 = total s (!p) 414 := by
      cases p
      · exact he.symm
      · exact he
    apply le_of_mul_le_mul_right _ hs
    have h1 := Nat.mul_le_mul_right l.2 (total_anti hs hr hr' p)
    have h2 := Nat.mul_le_mul_right r.2 (total_anti hl hs hl' (!p))
    rw [e] at h1
    linarith
  rcases hh with h'|h'
  · exact h'.not_ge (h true)
  · exact h'.not_ge (h false)

theorem exhaust {s : Fr} (hs : 0 < s.2) (hn : s.1 ≤ 414)
    (ht : s.1 < 412*s.2) (he : lo s = hi s)
    {l : Fr} {xs : List (Fr × Fr)} (hc : covers l xs) (hl : l.1*s.2 < s.1*l.2) :
    False := by
  induction xs generalizing l with
  | nil =>
    have hj : jump l (412,1) := by
      unfold jump
      simpa only [covers,chkJump,decide_eq_true_eq] using hc
    have hf : 412*s.2 ≤ s.1*1 := cross hj hl hn
    omega
  | cons h t ih =>
    obtain ⟨v,w⟩ := h
    have hj : ((0 < v.2 ∧ 0 < w.2) ∧ jump l v) ∧ safe v w := by
      simp only [covers,chkJump,chkSafe,Bool.and_eq_true,decide_eq_true_eq] at hc
      exact hc.1
    by_cases h : s.1*w.2 ≤ w.1*s.2
    · exact avoid hj.2 hj.1.1.1 hj.1.1.2 hs (cross hj.1.2 hl hn) h he
    · apply ih (l:=w) _ (lt_of_not_ge h)
      simp only [covers,Bool.and_eq_true] at hc
      exact hc.2

theorem no_balance {s : Fr} (hs : 0 < s.2) (hn : s.1 ≤ 414)
    (hg : s.2 < s.1) (ht : s.1 < 412*s.2) : lo s ≠ hi s := by
  intro h
  exact exhaust hs hn ht h coverage (by simp only [one_mul,mul_one]; exact hg)

end MAIS.CoinLine.Parity.DownCheck
