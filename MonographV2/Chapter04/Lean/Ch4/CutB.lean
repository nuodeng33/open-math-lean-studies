import Ch4.CutLaws
import PairLaurent.Main

/-! The finite B trial gives simultaneous real polynomial equations of
degree at most three, even when both linear constraints disappear. -/
namespace MultiplicationBudget.PairDecision
open ABCCommon PairB PairPrefix Polynomial
noncomputable section

def Bound (n : ℕ) (f : ℝ → ℝ) :=
  ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ t, f t = p.eval t

variable {n m : ℕ} {f g : ℝ → ℝ}

lemma Bound.const (c : ℝ) : Bound 0 (fun _ => c) :=
  ⟨C c,by simp,fun _ => by simp⟩

lemma Bound.id : Bound 1 (fun x => x) :=
  ⟨X,by simp,fun _ => by simp⟩

lemma Bound.weaken (h : Bound n f) (hn : n ≤ m) : Bound m f := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp.trans hn,he⟩

lemma Bound.add (h : Bound n f) (k : Bound n g) : Bound n (fun x => f x + g x) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  exact ⟨p+q,(natDegree_add_le p q).trans (max_le hp hq),fun _ => by simp only [h,k,eval_add]⟩

lemma Bound.sub (h : Bound n f) (k : Bound n g) : Bound n (fun x => f x - g x) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  exact ⟨p-q,(natDegree_sub_le p q).trans (max_le hp hq),fun _ => by simp only [h,k,eval_sub]⟩

lemma Bound.mul (h : Bound n f) (k : Bound m g) :
    Bound (n+m) (fun x => f x * g x) := by
  obtain ⟨p,hp,h⟩ := h
  obtain ⟨q,hq,k⟩ := k
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun _ => by simp only [h,k,eval_mul]⟩

lemma y_bound (d : Data) (i : Fin 3) : Bound 3 (fun t => y d t i) := by
  have k := Bound.const
  have a (u : ℝ) : Bound 1 (fun _ => u) := (k u).weaken (by decide)
  have hn (j : Fin 6) : Bound 1 (fun t => PairB.n d t j) :=
    (a (d.2.2 j)).sub (Bound.id.mul (k (Z d.1 j)))
  have hc : Bound 1 (c d) := (a (d.2.1 0)).add (Bound.id.mul (k (d.1 2)))
  have hf : Bound 1 (PairB.f d) := (a (d.2.1 1)).add (Bound.id.mul (k (d.1 3)))
  have h₁ : Bound 1 (first d) := hn 0
  have h₂ : Bound 2 (second d) := ((hn 1).weaken (by decide)).sub (h₁.mul hc)
  have h₃ : Bound 2 (third d) := ((hn 2).weaken (by decide)).sub (h₁.mul hf)
  have hw (j : Fin 8) : Bound 3 (fun t => first d t*t*d.1 j) :=
    ((h₁.mul Bound.id).mul (k (d.1 j))).weaken (by decide)
  fin_cases i
  · exact (((hn 3).weaken (by decide : 1 ≤ 3)).sub (Bound.id.mul h₂)).sub (hw 5)
  · exact (((hn 4).weaken (by decide : 1 ≤ 3)).sub (Bound.id.mul h₃)).sub (hw 6)
  exact ((((hn 5).weaken (by decide : 1 ≤ 3)).sub (hc.mul h₃)).sub (hf.mul h₂)).sub (hw 7)

lemma b_minors (d : Data) (i j : Fin 3) :
    Bound 3 (fun b => x d i*y d b j-x d j*y d b i) :=
  ((Bound.const (x d i)).mul (y_bound d j)).sub ((Bound.const (x d j)).mul (y_bound d i))

theorem free_cubics (d : Data) (hh : d.1 4 = 0) (hw : d.1 7 = 0)
    (hr : d.2.1 2 = 0) (hs : d.2.1 3 = 0) :
    ∃ P : Fin 3 → Fin 3 → ℝ[X], (∀ i j, (P i j).natDegree ≤ 3) ∧
      ∀ b, finiteTrial d b ↔ ∀ i j, (P i j).eval b = 0 := by
  choose P hP he using b_minors d
  refine ⟨P,hP,?_⟩
  intro b
  simp only [finiteTrial,linear,hh,hw,hr,hs,neg_zero,zero_mul,true_and,parallel]
  simp only [←he,sub_eq_zero]

theorem fixed_h (d : Data) (hh : d.1 4 ≠ 0) :
    (∃ b, finiteTrial d b) ↔ finiteTrial d (-d.2.1 2 / d.1 4) := by
  constructor
  · rintro ⟨b,h⟩
    have he : -d.2.1 2 / d.1 4 = b := (div_eq_iff hh).mpr (by linarith only [h.1.1])
    rwa [he]
  exact fun h => ⟨_,h⟩

theorem fixed_w (d : Data) (hw : d.1 7 ≠ 0) :
    (∃ b, finiteTrial d b) ↔ finiteTrial d (-d.2.1 3 / d.1 7) := by
  constructor
  · rintro ⟨b,h⟩
    have he : -d.2.1 3 / d.1 7 = b := (div_eq_iff hw).mpr (by linarith only [h.1.2])
    rwa [he]
  exact fun h => ⟨_,h⟩

theorem cuts_B (d : Data) : Cuts (finiteTrial d) := by
  have c := Poly.const
  apply Cuts.and
  · exact ((c (d.2.1 2)).eq ((c (-(d.1 4))).mul Poly.id)).and
      ((c (d.2.1 3)).eq ((c (-(d.1 7))).mul Poly.id))
  apply Cuts.forall_finite
  intro i
  apply Cuts.forall_finite
  intro j
  obtain ⟨p,_,hp⟩ := b_minors d i j
  have h : Poly (fun b => x d i*y d b j-x d j*y d b i) := ⟨p,hp⟩
  simpa only [sub_eq_zero] using h.eq (c 0)

theorem b_joint_finite {G D : ℝ[X]} (hg : Head 20 G) (hd : Head 12 D) :
    let d := PairBReal.recover G D
    ∃ s : Finset ℝ, (∀ x y, SameCut s x y → (finiteTrial d x ↔ finiteTrial d y)) ∧
      ((vec 20 G,vec 12 D) ∈ closure (joint 20 12 Pair) ↔
       PairLaurent.errorB G D = 0 ∧ ((∃ b ∈ samples s, finiteTrial d b) ∨ infiniteTrial d)) := by
  obtain ⟨s,hs,h⟩ := (cuts_B (PairBReal.recover G D)).sampling
  exact ⟨s,hs,by rw [PairBReal.joint_iff hg hd,PairLaurent.head_B,criterion,h]⟩

#print axioms Bound
#print axioms Bound.const
#print axioms Bound.id
#print axioms Bound.weaken
#print axioms Bound.add
#print axioms Bound.sub
#print axioms Bound.mul
#print axioms y_bound
#print axioms b_minors
#print axioms free_cubics
#print axioms fixed_h
#print axioms fixed_w
#print axioms cuts_B
#print axioms b_joint_finite
end
end MultiplicationBudget.PairDecision
