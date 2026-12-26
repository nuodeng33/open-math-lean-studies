module

public import RankCompetition.NR01.TransferResponseBound
public import RankCompetition.NR01.TransferSector

/-! Once all prescribed vertex and side responses are present,
no other unit-input outputs can occur except at the two poles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.Feedback
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ} {R : Mirror r} {h u v ρ t : ℝ}

def AtVertex (n : ℕ) (h u v : ℝ) :=
  h = 0 ∧ ∃ i : Fin n, u = cos (ray i) ∧ v = sin (ray i)

def AtSide (n : ℕ) (h u v : ℝ) :=
  h = (cos (theta n)^2-1)/(cos (theta n)^2+1) ∧
  ∃ i : Fin n, u = 2*cos (theta n)/(cos (theta n)^2+1)*cos (axis i) ∧
               v = 2*cos (theta n)/(cos (theta n)^2+1)*sin (axis i)

def AtPole (h u v : ℝ) := (h = 1 ∨ h = -1) ∧ u = 0 ∧ v = 0

lemma Realizes.in_sector (hr : Realizes R n) (hn : 3 ≤ n)
    (ho : Out R 1 h u v) (hp : 0 < ρ) (he : h^2 + ρ^2 = 1)
    {i : Fin n} (hl : ray i ≤ t) (hu : t < ray i + 2 * theta n)
    (hx : ρ * cos t = u) (hy : ρ * sin t = v) :
    AtVertex n h u v ∨ AtSide n h u v := by
  have hs : ρ * cos (t-axis i) ≤ cos (theta n)*(1-h) := by
    have hh := hr.side_line hn ho i
    rw [← hx,← hy] at hh
    rw [cos_sub]
    linarith
  have hv (j : Fin n) : ρ * cos (t-ray j) ≤ 1+h := by
    have hh := hr.vertex_line ho j
    rw [← hx,← hy] at hh
    rw [cos_sub]
    linarith
  have hside (ht : t = axis i)
      (hh : h = (cos (theta n)^2-1)/(cos (theta n)^2+1))
      (hρ : ρ = 2*cos (theta n)/(cos (theta n)^2+1)) : AtSide n h u v :=
    ⟨hh,i,by rw [← hx,ht,hρ],by rw [← hy,ht,hρ]⟩
  rcases le_or_gt t (axis i) with ht|ht
  · have hu' := hs
    rw [← cos_neg,neg_sub,axis,show ray i+theta n-t = theta n-(t-ray i) by ring] at hu'
    rcases sector hn hp he (sub_nonneg.mpr hl) (by unfold axis at ht;linarith)
        (hv i) hu' with ⟨ht',hh,hρ⟩|⟨ht',hh,hρ⟩
    · have e := sub_eq_zero.mp ht'
      exact Or.inl ⟨hh,i,by rw [← hx,e,hρ,one_mul],by rw [← hy,e,hρ,one_mul]⟩
    exact Or.inr (hside (by unfold axis;linarith) hh hρ)
  let δ := ray i + 2 * theta n - t
  have hv' : ρ*cos δ ≤ 1+h := by
    have hq := hv (after i)
    rw [cos_sub,(after_angle i).1,(after_angle i).2] at hq
    unfold δ
    rw [cos_sub]
    linarith
  have hs' : ρ * cos (theta n - δ) ≤ cos (theta n)*(1-h) := by
    rw [show theta n - δ = t-axis i by unfold axis δ;ring]
    exact hs
  have hd : 0 < δ := sub_pos.mpr hu
  rcases sector hn hp he hd.le (by unfold axis at ht;unfold δ;linarith)
      hv' hs' with ⟨e,_,_⟩|⟨e,_,_⟩
  · exact (hd.ne' e).elim
  unfold δ at e
  unfold axis at ht
  linarith

theorem Realizes.classify (hr : Realizes R n) (hn : 3 ≤ n) (ho : Out R 1 h u v) :
    AtVertex n h u v ∨ AtSide n h u v ∨ AtPole h u v := by
  let z : ℂ := ⟨u,v⟩
  have hp : ‖z‖^2 = u^2 + v^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have he : h^2+‖z‖^2 = 1 := by linarith [ho.radius]
  rcases (norm_nonneg z).eq_or_lt with h₀|h₀
  · have hz := norm_eq_zero.mp h₀.symm
    have hu : u = 0 := congrArg Complex.re hz
    have hv : v = 0 := congrArg Complex.im hz
    rw [← h₀] at he
    have hf : (h-1)*(h+1) = 0 := by linarith
    exact .inr (.inr ⟨(mul_eq_zero.mp hf).imp sub_eq_zero.mp (fun e => by linarith),hu,hv⟩)
  obtain ⟨t,ht,ht',hx,hy⟩ := polar_pos z
  obtain ⟨i,h₁,h₂⟩ := angle_sector hn ht ht'
  exact (hr.in_sector hn ho h₀ he h₁ h₂ hx hy).imp id Or.inl

end RankCompetition.NR01.Transfer.Feedback
