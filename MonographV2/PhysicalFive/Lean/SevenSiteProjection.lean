import ReciprocalContact
import StructureCompetition.Marks45.Prefix
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots
noncomputable section
open Set
open StructureCompetition.Marks45
/-- Definitionally the Site of the 87-module Transition45 package. -/
abbrev MarkSite := (Fin 3 ⊕ Unit) ⊕ Fin 3
def contact : MarkSite := .inl (.inr ())
def arms (a b c : ℝ) : MarkSite → ℝ × ℝ
 | .inl (.inl i) => ![(a,b),(a,c),(b,c)] i
 | .inl (.inr _) => (0,0)
 | .inr i => ![(a,0),(0,b),(0,c)] i

/-- Assemble only the two incidence coordinates and the x(v) line.
The shared frame and the other twelve arm entries remain unrestricted;
this is deliberately not an assertion of a full 39-row solution. -/
def markedChart (y : ℝ) (t : ℝ × ℝ) (u : Eleven) (l r : Thirteen) : Chart :=
  (u,Function.update l 0 (-1-y),Function.update r 0 (tangentSlope y),t.1+t.2,t.1*t.2)

theorem markChart_guard {y : ℝ} (hy : y ∈ Ioo lo hi) (t : ℝ × ℝ)
 (u : Eleven) (l r : Thirteen) (v : ℝ) : armGuard (markedChart y t u l r) v := by
 simpa [armGuard,markedChart,interpolate,mul_comm] using discriminant_all hy v

theorem markChart_positions (y : ℝ) (t : ℝ × ℝ) (u : Eleven) (l r : Thirteen) (v : ℝ) :
 root (markedChart y t u l r) v ↔ v=t.1 ∨ v=t.2 := by
 unfold root
 change v^2-(t.1+t.2)*v+t.1*t.2=0 ↔ _
 rw [show v^2-(t.1+t.2)*v+t.1*t.2=(v-t.1)*(v-t.2) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]

theorem markChart_disc (y : ℝ) (t : ℝ × ℝ) (u : Eleven) (l r : Thirteen) :
 discriminant (markedChart y t u l r) = (t.1-t.2)^2 := by unfold discriminant markedChart; dsimp;ring

private theorem sorted_unique (a b c d : ℝ) (hab : a≤b) (hcd : c≤d)
 (hs : a+b=c+d) (hp : a*b=c*d) : a=c ∧ b=d := by
 have e : (a-c)*(a-d)=0 := by linear_combination a*hs-hp
 rcases mul_eq_zero.mp e with e|e <;> constructor <;> linarith

private theorem sorted_arms {a b c : ℝ} (ha : a<0) (hb : 0<b) (hc : b<c) (i : MarkSite) :
 (arms a b c i).1 ≤ (arms a b c i).2 := by
 rcases i with (j|j)|j
 · fin_cases j <;> dsimp [arms] <;> linarith
 · exact le_rfl
 · fin_cases j <;> dsimp [arms] <;> linarith

private theorem arms_injective {a b c : ℝ} (ha : a<0) (hb : 0<b) (hc : b<c) :
 Function.Injective (arms a b c) := by
 intro i j e
 have ab := ne_of_lt (lt_trans ha hb)
 have ac := ne_of_lt (lt_trans (lt_trans ha hb) hc)
 have bc := ne_of_lt hc
 have a0 := ne_of_lt ha
 have b0 := ne_of_gt hb
 have c0 := ne_of_gt (lt_trans hb hc)
 rcases i with (i|⟨⟩)|i <;> rcases j with (j|⟨⟩)|j <;>
  (try fin_cases i) <;> (try fin_cases j) <;>
  simp_all [arms]

theorem seven_distinct_charts {a b c : ℝ} (ha : a<0) (hb : 0<b) (hc : b<c)
 (y : ℝ) (u : MarkSite → Eleven) (l r : MarkSite → Thirteen) :
 Function.Injective (fun i => markedChart y (arms a b c i) (u i) (l i) (r i)) := by
 intro i j eq
 have hs := congrArg (fun z : Chart => z.2.2.2.1) eq
 have hp := congrArg (fun z : Chart => z.2.2.2.2) eq
 apply arms_injective ha hb hc
 exact Prod.ext (sorted_unique _ _ _ _ (sorted_arms ha hb hc _) (sorted_arms ha hb hc _) hs hp).1
                (sorted_unique _ _ _ _ (sorted_arms ha hb hc _) (sorted_arms ha hb hc _) hs hp).2

theorem seven_disc {a b c : ℝ} (ha : a<0) (hb : 0<b) (hc : b<c)
 (y : ℝ) (u : MarkSite → Eleven) (l r : MarkSite → Thirteen) (i : MarkSite) :
  0 < discriminant (markedChart y (arms a b c i) (u i) (l i) (r i)) ↔ i ≠ contact := by
 rw [markChart_disc]
 rcases i with (i|⟨⟩)|i
 · fin_cases i <;> dsimp [arms,contact] <;> norm_num <;> nlinarith [sq_pos_of_neg (sub_neg.mpr hc),sq_pos_of_neg (sub_neg.mpr (lt_trans ha hb)),sq_pos_of_neg (sub_neg.mpr (lt_trans (lt_trans ha hb) hc))]
 · simp [arms,contact]
 · fin_cases i <;> dsimp [arms,contact] <;> norm_num <;> nlinarith [sq_pos_of_neg ha,sq_pos_of_pos hb,sq_pos_of_pos (lt_trans hb hc)]

private theorem unique_aux {y v : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
 (e : v = 0 ∨ finiteTest y v⁻¹=0) :
 ∃! z, reciprocalRows v (y-tangentSlope y*v) z = (0,0) := by
 by_cases hv : v=0
 · subst v
   refine ⟨zeroArm y,?_,?_⟩
   · simpa [hp] using (reciprocal_contact y (zeroArm y)).2 ⟨hp,rfl⟩
   · intro w hw;apply ((reciprocal_contact y w).1 ?_).2; simpa using hw
 · have he := e.resolve_left hv
   let z := (tangentSlope y*v-q0 y v⁻¹ / q1 y v⁻¹)/v
   have eqn : y-tangentSlope y*v+v*z=y-q0 y v⁻¹/q1 y v⁻¹ := by
     unfold z
     rw [show v*((tangentSlope y*v-q0 y v⁻¹/q1 y v⁻¹)/v) = tangentSlope y*v-q0 y v⁻¹/q1 y v⁻¹ by field_simp]
     ring
   refine ⟨z,(reciprocal_all hy hp v z).2 (Or.inr ⟨hv,he,eqn⟩),?_⟩
   intro w ew
   rcases (reciprocal_all hy hp v w).1 ew with h0|⟨_,_,hw⟩
   · exact False.elim (hv h0.1)
   · apply mul_left_cancel₀ hv;linarith only [hw,eqn]

private theorem coord_options (a b c : ℝ) (i : MarkSite) (v : ℝ)
 (hv : v=(arms a b c i).1 ∨ v=(arms a b c i).2) :
 v = 0 ∨ v = a ∨ v = b ∨ v = c := by
 rcases i with (i|⟨⟩)|i <;> (try fin_cases i) <;> rcases hv with h|h <;> simp [arms] at h <;> simp [h]

/-- Actual roots of the published compensation center supply seven distinct chart
projections, all their marked roots solve the actual lower equations with a UNIQUE
auxiliary arm coordinate, the arm guard holds globally, and exactly one site has
nonpositive discriminant. The remaining chart entries are explicitly still free. -/
theorem concrete_seven_projection :
 ∃ y ∈ Ioo lo hi, Phi y=0 ∧ ∃ a b c : ℝ, a<0 ∧ 0<b ∧ b<c ∧
 ∀ (u : MarkSite → Eleven) (l r : MarkSite → Thirteen),
 let chart := fun i => markedChart y (arms a b c i) (u i) (l i) (r i)
 Function.Injective chart ∧ (∀ i v, armGuard (chart i) v) ∧
 (∀ i, 0 < discriminant (chart i) ↔ i ≠ contact) ∧
 (∀ i v, root (chart i) v → ∃! z, reciprocalRows v (y-tangentSlope y*v) z = (0,0)) := by
 obtain ⟨y,hy,hp,_⟩ := phi_unique
 obtain ⟨t,ht,s,hs,q,hq,_,he⟩ := three_finite_positions hy
 have ht' : t⁻¹ < 0 := inv_neg_iff.mpr (by linarith [ht.2])
 have hq' : 0 < q⁻¹ := inv_pos.mpr (by linarith [hq.1])
 have hqs : q⁻¹ < s⁻¹ := (inv_lt_inv₀ (by linarith [hq.1]) hs.1).2 (by linarith [hs.2,hq.1])
 refine ⟨y,hy,hp,t⁻¹,q⁻¹,s⁻¹,ht',hq',hqs,?_⟩
 intro u l r
 refine ⟨seven_distinct_charts ht' hq' hqs y u l r,fun i v => markChart_guard hy _ _ _ _ v,seven_disc ht' hq' hqs y u l r,?_⟩
 intro i v ev
 have hw := coord_options _ _ _ i v ((markChart_positions _ _ _ _ _ _).1 ev)
 apply unique_aux hy hp
 rcases hw with h|h|h|h
 · exact Or.inl h
 · right;rw [h,inv_inv];exact (he _).2 (Or.inl rfl)
 · right;rw [h,inv_inv];exact (he _).2 (Or.inr (Or.inr rfl))
 · right;rw [h,inv_inv];exact (he _).2 (Or.inr (Or.inl rfl))

#print axioms seven_distinct_charts
#print axioms seven_disc
#print axioms markChart_guard
#print axioms markChart_positions
#print axioms concrete_seven_projection
end
end StructureCompetition.Physical45.CompensationRoots

