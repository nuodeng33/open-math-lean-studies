import TideBuild

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

theorem small_solution {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    {u v w : Vec n} (hu : integral u) (hv : integral v) (hw : integral w)
    (he : relation p c u v w) (hb : length u v w ≤ limit p c) :
    (u=w ∧ v=w) ∨ probe p c u v w := by
  have hp3 : 3 ≤ (p:ℚ) := by exact_mod_cast hp
  have hc2 : 2 ≤ (c:ℚ) := by exact_mod_cast hc
  have hn5 : 5 ≤ n := by nlinarith
  have hn' : 9*(p:ℚ)^2 ≤ (n:ℚ) := by exact_mod_cast hn
  obtain ⟨x,h1,h2⟩ := center p c hp3 u v w he
  have hU := integral_sub hu hw
  have hV := integral_sub hv hw
  rw [h1] at hU
  rw [h2] at hV
  have hc1 := cost_win (p:=p) (c:=c) h1 h2
  unfold length limit at hb
  have hL : size (pressure p ((c:ℚ)+1) x) ≤ ((c:ℚ)+1)*((p:ℚ)^2+2*p) := by
    linarith [size_pos w]
  rcases cutoff hp (by linarith : 3 ≤ (c:ℚ)+1) hn'
    (recover_lap p c hU hV) hU hL with h|h
  · subst x
    have hz : weight p (0:Vec n)=0 := (wm p).map_zero
    rw [hz,sub_eq_zero] at h1
    have hb0 : pressure p c (0:Vec n)=0 := by
      rw [pressure,hz,smul_zero,add_zero]
      funext j
      simp [lap,shift]
    rw [hb0,neg_zero,sub_eq_zero] at h2
    exact Or.inl ⟨h1,h2⟩
  · rw [mass_pressure hn5 hp3 (by linarith : 2 ≤ (c:ℚ)+1) h] at hc1
    have he0 : w=0 := size_zero (by linarith)
    rw [he0,sub_zero] at h1 h2
    exact Or.inr ⟨x,h,h1,h2,he0⟩

def properInput (p c : ℕ) (u v w : Vec n) : Prop :=
  relation p c u v w ∧ integral u ∧ integral v ∧ integral w ∧ ¬ (u=w ∧ v=w)

theorem classify {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    (u v w : Vec n) :
    properInput p c u v w ∧ length u v w ≤ limit p c ↔ probe p c u v w := by
  have hn5 : 5 ≤ n := by nlinarith
  constructor
  · rintro ⟨⟨hr,hu,hv,hw,hne⟩,hL⟩
    exact (small_solution hp hc hn hu hv hw hr hL).resolve_left hne
  · intro he
    obtain ⟨hr,hu,hv,hw,hL,hne⟩ := budget_probe hp hc hn5 he
    exact ⟨⟨hr,hu,hv,hw,fun hf => hne hf.1⟩,hL.le⟩

theorem attained {p c : ℕ} (hp : 3 ≤ p) (hc : 2 ≤ c) (hn : 9*p^2 ≤ n)
    (i : ZMod n) (z : ℚ) (hz : z=1 ∨ z= -1) :
    let x := spot i z
    let u := weight p x
    let v := -pressure p c x
    properInput p c u v 0 ∧ length u v 0 = limit p c := by
  intro x u v
  have ha : atom x := by
    exact ⟨i,by simpa [x,spot] using hz,fun j hj => by simp [x,spot,hj]⟩
  have hb : probe p c u v 0 := ⟨x,ha,rfl,rfl,rfl⟩
  exact ⟨((classify hp hc hn _ _ _).mpr hb).1,(budget_probe hp hc (by nlinarith) hb).2.2.2.2.1⟩

end
end ShortLevel
