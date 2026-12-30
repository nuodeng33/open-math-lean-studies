import KSFullSigmaDegree

namespace KSDegree
open Complex Filter Set Topology
noncomputable section

def box := Set.image (fun p : ℝ × ℝ => (p.1:ℂ)+p.2*I)
  (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)

def Covered (S : Finset ℂ) (f : ℂ → ℂ) := ∀ z ∈ box, f z = 0 → z ∈ S

theorem coverZeros {f : ℂ → ℂ} (h : Differentiable ℂ f) (ng : ∃ z, f z ≠ 0) :
    ∃ S, Covered S f := by
  classical
  obtain ⟨w,hw⟩ := ng
  have k : IsCompact box := by simpa [box] using KSSeed.compactSquare 1
  have m := (h.differentiableOn.analyticOnNhd isOpen_univ).preimage_zero_mem_codiscrete hw
  have e := k.finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (Set.subset_univ box) m)
  refine ⟨e.toFinset,fun z hz h₀ => e.mem_toFinset.mpr ⟨hz,?_⟩⟩
  simp [h₀]

theorem inBox (z : ℂ) : ∃ a b : ℤ, z+a+b*I ∈ box := by
  obtain ⟨a,ha⟩ := KSSeed.reduce 1 one_pos z.re
  obtain ⟨b,hb⟩ := KSSeed.reduce 1 one_pos z.im
  simp only [Nat.cast_one,mul_one] at ha hb
  refine ⟨a,b,(z.re+a,z.im+b),⟨ha,hb⟩,?_⟩
  apply Complex.ext <;> simp

theorem finiteOrder {f : ℂ → ℂ} (h : Differentiable ℂ f) (ng : ∃ z, f z ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := by
  rw [ne_eq,AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z
    (fun x => h.differentiableOn.analyticOnNhd isOpen_univ x trivial)]
  rintro rfl
  simp at ng

def count (S : Finset ℂ) (f : ℂ → ℂ) := ∑ z ∈ S, analyticOrderNatAt f z

theorem countDrop {S : Finset ℂ} {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (nf : ∃ z, f z ≠ 0) (ng : ∃ z, g z ≠ 0)
    (a : ℂ) (ha : a ∈ S) (zero : g a = 0) :
    count S f < count S (f*g) := by
  have h (z : ℂ) : analyticOrderNatAt (f*g) z =
      analyticOrderNatAt f z + analyticOrderNatAt g z :=
    analyticOrderNatAt_mul (hf.differentiableOn.analyticOnNhd isOpen_univ z trivial)
      (hg.differentiableOn.analyticOnNhd isOpen_univ z trivial)
      (finiteOrder hf nf z) (finiteOrder hg ng z)
  apply Finset.sum_lt_sum
  · intro z _
    rw [h]
    omega
  have nt : analyticOrderAt g a ≠ 0 :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ a trivial).analyticOrderAt_ne_zero.mpr zero
  exact ⟨a,ha,by rw [h];exact Nat.lt_add_of_pos_right (ENat.toNat_pos nt (finiteOrder hg ng a))⟩

theorem lesser (S : Finset ℂ) (m : ℕ) {d : ℤ} {f : ℂ → ℂ} (s : Section d f)
    (nf : ∃ z, f z ≠ 0) (cover : Covered S f) (b : count S f ≤ m) : 0 ≤ d := by
  induction m using Nat.strong_induction_on generalizing d f with
  | ind m ih =>
    by_cases n : ∀ z, f z ≠ 0
    · rw [s.nowhere n]
    push Not at n
    obtain ⟨z,hz⟩ := n
    obtain ⟨a,c,ha⟩ := inBox z
    let p := z+a+c*I
    have hp := s.vanishesAgain z hz a c
    have w := blockZeros s p hp
    have q := divided s (blockSection 1 p) (blockLive one_pos p) w (blockSimple one_pos p)
    have idf : cut f (block 1 p) * block 1 p = f := funext (multCut w)
    have ng : ∃ z, cut f (block 1 p) z ≠ 0 := by
      obtain ⟨r,hr⟩ := nf
      refine ⟨r,fun u => hr ?_⟩
      rw [←multCut w r,u,zero_mul]
    have t := countDrop q.entire (blockSection 1 p).entire ng (blockLive one_pos p) p
      (cover _ ha hp) (by simp [block,sigmaZero])
    rw [idf] at t
    have e : Covered S (cut f (block 1 p)) := by
      intro r hr er
      exact cover r hr (by rw [←multCut w r,er,zero_mul])
    have k := ih _ (lt_of_lt_of_le t b) q ng e le_rfl
    norm_num at k
    omega

theorem nonnegative {d : ℤ} {f : ℂ → ℂ} (s : Section d f) (nf : ∃ z, f z ≠ 0) : 0 ≤ d := by
  obtain ⟨S,h⟩ := coverZeros s.entire nf
  exact lesser S _ s nf h le_rfl

theorem survives {d : ℤ} {f : ℂ → ℂ} (s : Section d f) (nf : ∃ z, f z ≠ 0)
    (k : ℕ) (hk : 0 < k) (hd : d < (k:ℤ)^2) (a : ℂ) :
    ∃ z : ℂ, block k a z = 0 ∧ f z ≠ 0 := by
  by_contra! he
  have t := divided s (blockSection k a) (blockLive hk a) he (blockSimple hk a)
  obtain ⟨x,hx⟩ := nf
  have p : 0 ≤ d-(k:ℤ)^2 := nonnegative t
      ⟨x,fun h => hx (by rw [←multCut he x,h,zero_mul])⟩
  omega

theorem noZeros {d : ℤ} {f : ℂ → ℂ} (s : Section d f)
    (nf : ∃ z, f z ≠ 0) (hd : d ≤ 0) : ∀ z, f z ≠ 0 := by
  intro z hz
  obtain ⟨w,k,t⟩ := survives s nf 1 one_pos (by norm_num;omega) z
  exact t (blockZeros s z hz w k)

end
end KSDegree