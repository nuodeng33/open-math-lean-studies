import ParityValJet
import ParityValLine
/-! Finite residue comparison, c = 0. Set β = 0 in a second residue
field. Then α also vanishes (including repeated roots), so the readouts
from index two onwards vanish. The first mask difference survives in c. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra F K]
  {z t G E α β d : K} {n : ℕ}


theorem at_zero_place {u : K} (h : Transcendental F u) :
    ∃ (L : Type) (_ : Field L) (P : Place K L), P.Red u 0 ∧
      ∀ x∈algebraicClosure F K, x ∈ P.V := by
  obtain ⟨V,y,rfl,hy,ha⟩ := auxiliary h
  let P : Place K (ResidueField V) := ⟨V,RingHom.id _⟩
  exact ⟨_,_,P,⟨y,rfl,hy⟩,fun x hx => ha x (mem_algebraicClosure_iff.mp hx)⟩

theorem algebraic_power {x : K} (F : Type) [Field F] [Algebra F K] (hn : 0<n) (h : x^n=1) :
    x∈algebraicClosure F K := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow hn
  rw [h]
  exact isAlgebraic_one ..

theorem turns_small (h : Spec F z t G α β) {x : Vec K} (ha : x.1=1)
    (hb : x.2.1=0) {L : Type} [Field L] (P : Place K L)
    (hα : P.Red α 0) (hβ : P.Red β 0) :
    ∀ i, (turns z t G x i).1 ∈ P.V ∧
      (turns z t G x (i+1)).1 ∈ P.V ∧ P.Red (turns z t G x (i+2)).1 0 := by
  have hs : P.Red (α+β) 0 := by simpa using hα.add hβ
  have hp : P.Red (α*β) 0 := hα.small_mul hβ.mem
  have hh (i : ℕ) (hu : (turns z t G x i).1∈P.V) (hv : (turns z t G x (i+1)).1∈P.V) :
      P.Red (turns z t G x (i+2)).1 0 := by
    rw [turns_recurrence h x i]
    simpa only [sub_zero] using (hs.small_mul hv).sub (hp.small_mul hu)
  intro i
  induction i with
  | zero =>
    have hu : (turns z t G x 0).1 ∈ P.V := by rw [turns,ha];exact P.V.one_mem
    have hv : (turns z t G x 1).1 ∈ P.V := by
      change z*x.1+t*x.2.1 ∈ P.V
      rw [ha,hb,mul_one,mul_zero,add_zero,h.sum]
      exact P.V.sub_mem hs.mem P.V.one_mem
    exact ⟨hu,hv,hh 0 hu hv⟩
  | succ i ih => exact ⟨ih.2.1,ih.2.2.mem,hh (i+1) ih.2.1 ih.2.2.mem⟩

theorem vertical_impossible (h : Spec F z t G α β) (hn : 2≤n)
    {x : Vec K} (ha : x.1=1) (hc : OnCut d x) (hv : x.2.2=0)
    {r r' : K} (he : turns z t G x n=r • x)
    {p q : ℕ → K} (hq : ∀ j, q j∈algebraicClosure F K)
    (hq₀ : q 0 ≠ 0) (hq₁ : q 1 = 0) (hj : jet z t G E p q x n=r' • x) : False := by
  have hn' : 0<n := lt_of_lt_of_le (by decide : 0<2) hn
  have hx : x≠0 := by
    intro hx
    rw [hx] at ha
    exact zero_ne_one ha
  obtain ⟨_,hb,hh⟩ := cut_vertical h hn' hx hc hv he
  obtain ⟨L,hL,P,hβ,hmem⟩ := at_zero_place h.tr
  have hα : P.Red α 0 := by
    have hu := hβ.small_mul (hmem _ (algebraic_power F hn' hh))
    rwa [mul_div_cancel₀ _ h.beta_ne] at hu
  have hsmall := turns_small h ha hb P hα hβ
  have hj' (j : ℕ) : P.Red ((jet z t G E p q x (j+2)).2.2-q 0) 0 := by
    induction j with
    | zero => simpa only [jet,tangent,turns,Prod.snd_zero,ha,hq₁,mul_one,
        zero_add,zero_mul,add_zero,sub_self] using P.red_zero
    | succ j ih =>
      change P.Red ((jet z t G E p q x (j+2)).2.2 +
        q (j+2)*(turns z t G x (j+2)).1 - q 0) 0
      rw [add_sub_right_comm,mul_comm (q _)]
      simpa only [zero_add] using ih.add ((hsmall j).2.2.small_mul (hmem _ (hq _)))
  have hz := hj' (n-2)
  rw [Nat.sub_add_cancel hn,hj,Prod.smul_snd,Prod.smul_snd,hv,smul_zero,zero_sub] at hz
  have hi := hmem _ ((algebraicClosure F K).inv_mem ((algebraicClosure F K).neg_mem (hq 0)))
  exact neg_ne_zero.mpr hq₀ (hz.not_unit hi)

#print axioms vertical_impossible

end MAIS.CoinLine.Parity.Val
