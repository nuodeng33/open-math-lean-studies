module

public import StructureCompetition.BinaryForms.Projective

/-! Homogeneous interpolation at projectively distinct real directions. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

variable {d e : ℕ} {P Q : ℝ[X]}

open Real

def perpendicular (t : ℝ) := lin (-sin t) (cos t)

theorem perpendicular_form (t : ℝ) : Form 1 (perpendicular t) := lin_form _ _

theorem perpendicular_value (s t : ℝ) : traceForm 1 (perpendicular s) t=sin (t-s) := by
  rw [traceForm,perpendicular,hom_lin,sin_sub]
  ring

theorem arc_nonzero {s t : ℝ} (hs : s∈period) (ht : t∈period) (ne : s≠t) :
    sin (t-s)≠0 := by
  obtain ⟨a,b⟩ := hs
  obtain ⟨e,f⟩ := ht
  rcases lt_or_gt_of_ne ne with h|h
  · exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [a,f])).ne'
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) (by linarith only [b,e])
  rw [←neg_sub s t,sin_neg]
  exact neg_ne_zero.mpr hp.ne'

def vanishAt (S : Finset ℝ) := ∏ s ∈ S, perpendicular s

theorem vanish_form (S : Finset ℝ) : Form S.card (vanishAt S) := by
  refine (natDegree_prod_le S perpendicular).trans ?_
  simpa using Finset.sum_le_sum (fun s (_ : s∈S) =>
    show (perpendicular s).natDegree≤1 from perpendicular_form s)

theorem vanish_value (S : Finset ℝ) (t : ℝ) :
    traceForm S.card (vanishAt S) t = ∏ s ∈ S, sin (t-s) := by
  induction S using Finset.induction_on with
  | empty => simp [traceForm,hom,vanishAt]
  | @insert s S hn ih =>
    rw [Finset.card_insert_of_notMem hn,add_comm]
    have e : vanishAt (insert s S) = perpendicular s * vanishAt S := Finset.prod_insert hn
    rw [e,trace_mul (perpendicular_form _) (vanish_form _),perpendicular_value,
      ih,Finset.prod_insert hn]

theorem vanish_zero {S : Finset ℝ} {t : ℝ} (ht : t∈S) :
    traceForm S.card (vanishAt S) t=0 := by
  rw [vanish_value]
  exact Finset.prod_eq_zero ht (by rw [sub_self,sin_zero])

theorem vanish_nonzero {S : Finset ℝ} {t : ℝ} (hs : ∀ s∈S, s∈period)
    (ht : t∈period) (hne : t∉S) : traceForm S.card (vanishAt S) t≠0 := by
  rw [vanish_value]
  exact Finset.prod_ne_zero_iff.mpr (fun s h => arc_nonzero (hs s h) ht (fun e => hne (e ▸ h)))

theorem trace_sum {ι : Type*} (S : Finset ι) (p : ι → ℝ[X]) (d : ℕ) (t : ℝ) :
    traceForm d (∑ i ∈ S, p i) t=∑ i ∈ S, traceForm d (p i) t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [traceForm,hom]
  | @insert s S hn ih => rw [Finset.sum_insert hn,Finset.sum_insert hn,trace_add,ih]

theorem interpolate {S : Finset ℝ} (hp : ∀ s∈S, s∈period) (hd : S.card≤d+1)
    (f : ℝ → ℝ) : ∃ P, Form d P ∧ ∀ s∈S, traceForm d P s=f s := by
  let D s := d-(S.erase s).card
  let B s := vanishAt (S.erase s)*atom (D s) (cos s) (sin s)
  have he (s) (hs : s∈S) : (S.erase s).card+D s=d := by
    unfold D
    rw [Finset.card_erase_of_mem hs]
    omega
  have hb (s) (hs : s∈S) : Form d (B s) := by
    exact he s hs ▸ (vanish_form (S.erase s)).mul (atom_form (D s) (cos s) (sin s))
  have hv (s) (hs : s∈S) (t : ℝ) :
      traceForm d (B s) t =
        traceForm (S.erase s).card (vanishAt (S.erase s)) t * cos (s-t)^D s := by
    conv_lhs => rw [←he s hs]
    unfold B
    rw [trace_mul (vanish_form _) (atom_form _ _ _)]
    rw [show traceForm (D s) (atom (D s) (cos s) (sin s)) t=cos (s-t)^D s by
      rw [traceForm,hom_atom,cos_sub]]
  let L (s : ℝ) := (f s / traceForm d (B s) s) • B s
  refine ⟨∑ s ∈ S, L s,natDegree_sum_le_of_forall_le S L (fun s hs => (hb s hs).scale _),
    fun t ht => ?_⟩
  rw [trace_sum,Finset.sum_eq_single_of_mem t ht]
  · have hne : traceForm d (B t) t≠0 := by
      rw [hv t ht,sub_self,cos_zero,one_pow,mul_one]
      exact vanish_nonzero (fun s hs => hp s (Finset.mem_of_mem_erase hs))
        (hp t ht) (Finset.notMem_erase _ _)
    unfold L
    rw [trace_scale,div_mul_cancel₀ _ hne]
  intro s hs ne
  unfold L
  rw [trace_scale,hv s hs t,vanish_zero (Finset.mem_erase.mpr ⟨ne.symm,ht⟩),zero_mul,mul_zero]

end
end StructureCompetition.BinaryForms
