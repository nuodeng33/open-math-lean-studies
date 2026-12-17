module

public import MAISO2MatrixLower

@[expose] public section

/-! Implementing a finite matrix game's mixed minimizing strategy in
the original adaptive problem. One rounded column must simultaneously
approximate all terminal losses and all grid probabilities. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}
variable [Fintype I] [Finite U] [Finite T] [Nonempty T]
    {p : I → U → ℝ} {L : T → I → ℝ} {v b : ℝ} {n : ℕ}

omit [Fintype I] [Finite U] [Finite T] [Nonempty T] in
theorem execute (hp : ∀ i q, p i q ∈ Icc (0:ℝ) 1)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hv : 0 ≤ v)
    (embed : U → Q) (out : T → Report K)
    (n : ℕ) (t : Tree U T n) :
    ∃ g : Payoff Q K, Plan Q K ζ n g ∧ ∀ π j x i,
      (∀ u, |freqAt ζ π (embed u)-p i u| ≤ v) →
      (∀ a, cost j x (out a) ≤ L a i + v) →
      g π j x ≤ game p L n t i + ((n:ℝ)+1)*v := by
  have stop (m : ℕ) (a : T) : ∃ g : Payoff Q K, Plan Q K ζ m g ∧ ∀ π j x i,
      (∀ u, |freqAt ζ π (embed u)-p i u| ≤ v) →
      (∀ z, cost j x (out z) ≤ L z i + v) → 0 ≤ v →
      g π j x ≤ L a i + ((m:ℝ)+1)*v := by
    let μ : Randomized K := ⟨Measure.dirac (out a),inferInstance⟩
    refine ⟨_,Plan.stop m μ,?_⟩
    intro π j x i _ h hv
    change E μ j x ≤ _
    simp only [E,μ,integral_dirac]
    linarith [h a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hv]
  induction n with
  | zero =>
    obtain ⟨g,hg,h⟩ := stop 0 t
    exact ⟨g,hg,fun π j x i hp hL => h π j x i hp hL hv⟩
  | succ n ih =>
    change T ⊕ (U × Tree U T n × Tree U T n) at t
    rcases t with t|⟨q,s,t⟩
    · obtain ⟨g,hg,h⟩ := stop (n+1) t
      exact ⟨g,hg,fun π j x i hp hL => h π j x i hp hL hv⟩
    · obtain ⟨f,hf,hf'⟩ := ih s
      obtain ⟨g,hg,hg'⟩ := ih t
      refine ⟨_,Plan.ask (embed q) hf hg,?_⟩
      intro π j x i hq hL
      have h := toss_error (hp i q) (hq q) (hf.bounds hz π j x) (hg.bounds hz π j x)
        (hf' π j x i hq hL) (hg' π j x i hq hL)
      rw [show (↑(n+1 : ℕ)+1:ℝ)*v = ((n:ℝ)+1)*v+v by push_cast; ring]
      exact h

theorem game_upper [Nonempty I] {S : Law Q K}
    (hs : viable S) (hp : ∀ i q, p i q ∈ Icc (0:ℝ) 1)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hv : 0 ≤ v)
    (embed : U → Q) (out : T → Report K)
    (h : ∀ π j x, (π,x) ∈ S j → ∃ i,
      (∀ u, |freqAt ζ π (embed u)-p i u| ≤ v) ∧
      (∀ a, cost j x (out a) ≤ L a i + v)) (n : ℕ) :
    R S ζ n ≤ value (game p L n) + ((n:ℝ)+1)*v := by
  choose g hg hu using execute (L:=L) hp hz hv embed out n
  obtain ⟨w,hw,hm⟩ := (matrix_min (game p L n)).1
  letI : MeasurableSpace (Tree U T n) := ⊤
  letI : MeasurableSingletonClass (Tree U T n) := ⟨fun _ => trivial⟩
  obtain ⟨μ,hμ,hi⟩ := finite_law hw
  letI := hμ
  refine csInf_le (ceil_bdd hs hz n) ?_
  refine ⟨_,Plan.tape μ g hg (fun π j x => (hi (fun t => g t π j x)).1),?_⟩
  intro π j x hx
  obtain ⟨i,hp,hL⟩ := h π j x hx
  rw [(hi (fun t => g t π j x)).2]
  apply le_trans (Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_left (hu t π j x i hp hL) (hw.1 t)))
  rw [show (∑ t, w t*(game p L n t i + ((n:ℝ)+1)*v)) =
      mixRow (game p L n) w i+((n:ℝ)+1)*v by
    simp only [mixRow,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hw.2,one_mul]]
  exact add_le_add (hm i) le_rfl

#print axioms game_upper

end
end MAIS.O2.Radius
