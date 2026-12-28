module
public import JetWords.HighBlock
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The two inverse branches on the small set give the original
    equation with its powers of the physical dilation restored. -/
namespace JetWords.LowPlane
open Set
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000

def powerRoot (w : ℝ) (n : ℕ) := |w| ^ ((1 : ℝ) / n)

def size (A B C : ℝ) :=
  max (powerRoot A 51) (max (powerRoot B 52) (powerRoot C 53))

theorem root_power (x : ℝ) (n : ℕ) (hn : 0 < n) :
    powerRoot x n ^ n = |x| := by
  unfold powerRoot
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]

private theorem normed {x R : ℝ} {n : ℕ} (hn : 0 < n)
    (hr : 0 < R) (le : powerRoot x n ≤ R) :
    |x / R^n| ≤ 1 ∧ (R = powerRoot x n → |x / R^n| = 1) := by
  rw [abs_div, abs_of_pos (pow_pos hr _)]
  have he := root_power x n hn
  constructor
  · rw [div_le_iff₀ (pow_pos hr _), one_mul, ← he]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg x) _) le n
  · intro eq
    have p : R^n = |x| := by rw [eq, he]
    exact (div_eq_iff (pow_pos hr _).ne').mpr (by rw [one_mul, p])

theorem normal_triple (A B C : ℝ) (h : 0 < size A B C) :
    ∃ a b c : ℝ, A = (size A B C)^51*a ∧ B = (size A B C)^52*b ∧ C = (size A B C)^53*c ∧
      |a| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1 ∧ (|a| = 1 ∨ |b| = 1 ∨ |c| = 1) := by
  let R := size A B C
  obtain ⟨ha,ea⟩ := normed (x:=A) (n:=51) (by decide) h (le_max_left _ _)
  obtain ⟨hb,eb⟩ := normed (x:=B) (n:=52) (by decide) h
    ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨hc,ec⟩ := normed (x:=C) (n:=53) (by decide) h
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨A/R^51,B/R^52,C/R^53,?_,?_,?_,ha,hb,hc,?_⟩
  · exact (mul_div_cancel₀ _ (pow_pos h 51).ne').symm
  · exact (mul_div_cancel₀ _ (pow_pos h 52).ne').symm
  · exact (mul_div_cancel₀ _ (pow_pos h 53).ne').symm
  rcases max_choice (powerRoot A 51) (max (powerRoot B 52) (powerRoot C 53)) with hA|hBC
  · exact Or.inl (ea hA)
  · rcases max_choice (powerRoot B 52) (powerRoot C 53) with hB|hC
    · exact Or.inr (Or.inl (eb (hBC.trans hB)))
    · exact Or.inr (Or.inr (ec (hBC.trans hC)))

structure Positive (t u : Block → ℝ) : Prop where
  ranges : ∀ z : Block, (∀ i, |z i| ≤ radius) →
    26/100 < t z ∧ t z < 27/100 ∧ 95/100 < u z ∧ u z < 96/100
  first : Controlled t
  second : Controlled u

structure Negative (t u : Block → ℝ) : Prop where
  ranges : ∀ z : Block, (∀ i, |z i| ≤ radius) →
    -17/100 < t z ∧ t z < -16/100 ∧ 17/100 < u z ∧ u z < 18/100
  first : Controlled t
  second : Controlled u

theorem choose {p q m n : Block → ℝ} (hp : Positive p q) (hm : Negative m n) (b : ℝ) :
    ∃ t u, Selected b t u ∧ ((t = p ∧ u = q) ∨ (t = m ∧ u = n)) := by
  rcases le_total b 0 with le|ge
  · refine ⟨p,q,⟨?_,hp.first,hp.second⟩,Or.inl ⟨rfl,rfl⟩⟩
    intro z hz
    obtain ⟨pl,pr,ql,qr⟩ := hp.ranges z hz
    have sign : 0 ≤ p z := by linarith
    rw [abs_of_nonneg sign]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos sign le,by linarith,pr,by linarith,by linarith⟩
  · refine ⟨m,n,⟨?_,hm.first,hm.second⟩,Or.inr ⟨rfl,rfl⟩⟩
    intro z hz
    obtain ⟨ml,mr,nl,nr⟩ := hm.ranges z hz
    have sign : m z ≤ 0 := by linarith
    rw [abs_of_nonpos sign]
    exact ⟨mul_nonpos_of_nonpos_of_nonneg sign ge,by linarith,by linarith,nl,by linarith⟩

private theorem physical {a b c t u δ v : ℝ} (R : ℝ) (sgn : δ=1 ∨ δ= -1)
    (h : v^53+t*b*v+δ*a*u*v^2-δ*c=0) :
    (R*δ*v)^53+t*(R^52*b)*(R*δ*v)+u*(R^51*a)*(R*δ*v)^2=R^53*c := by
  rcases sgn with e|e
  · subst δ
    linear_combination R^53 * h
  · subst δ
    linear_combination -R^53 * h

theorem physical_root {p q m n : Block → ℝ} (hp : Positive p q) (hm : Negative m n)
    {y : Block} {A B C : ℝ} (hr : 0 < size A B C) (hs : Small y (size A B C)) :
    ∃ s : ℝ, s ≠ 0 ∧ (∀ i, |y i / s^weight i| ≤ radius) ∧
      ∃ t u, ((t = p ∧ u = q) ∨ (t = m ∧ u = n)) ∧
      s^53 + t (fun i => y i / s^weight i) * B * s +
        u (fun i => y i / s^weight i) * A * s^2 = C := by
  let R := size A B C
  obtain ⟨a,b,c,Ae,Be,Ce,ha,hb,hc,edge⟩ := normal_triple A B C hr
  obtain ⟨t,u,branch,which⟩ := choose hp hm b
  have abs_sign (δ : ℝ) (eq : δ=1 ∨ δ= -1) : |δ| = 1 := by
    rcases eq with e|e <;> simp [e]
  obtain ⟨δ,v,_,sgn,hv,hg,_,_⟩ := signed_scale ha hb hc edge
    (fun δ => t ∘ scaled y R δ) (fun δ => u ∘ scaled y R δ)
    (fun δ e => branch.window hr hs (abs_sign δ e))
  have hd := abs_sign δ sgn
  have ne : δ ≠ 0 := by intro e; simp [e] at hd
  have v0 : 0 < v := by linarith [hv.1]
  refine ⟨R*δ*v,mul_ne_zero (mul_ne_zero hr.ne' ne) v0.ne',
    scaled_bound hr hs hd hv.1.le,t,u,which,?_⟩
  have eq := physical (t:=t (scaled y R δ v)) (u:=u (scaled y R δ v))
    (a:=a) (b:=b) (c:=c) (v:=v) R sgn hg
  change A = R^51*a at Ae
  change B = R^52*b at Be
  change C = R^53*c at Ce
  rw [← Ae,← Be,← Ce] at eq
  exact eq

#print axioms normal_triple
#print axioms choose
#print axioms physical_root
end
end JetWords.LowPlane
