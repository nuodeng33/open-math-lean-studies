import KSFullRatClear

namespace KSGram
open KSFull KSClifford Finset
open scoped Matrix
noncomputable section

def liftable (p : M ℝ → Prop) (X : M ℝ) := QMatrix X ∧ p X

def bySquares (p : M ℝ → Prop) (c : ℚ → Prop) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (F : I → M ℝ) (w : I → ℚ),
    (∀ i, p (F i) ∧ integral (F i) ∧ c (w i)) ∧
    (∑ i, (w i:ℝ) • sq4 (F i)) = zL ℝ

def signed (p : M ℝ → Prop) := bySquares p (fun _ => True)
def effective (p : M ℝ → Prop) := bySquares p (fun t => 0 < t)

variable {p q : M ℝ → Prop} {c : ℚ → Prop}

theorem bySquares.weaken (a : bySquares p c) (h : ∀ X, p X → q X) : bySquares q c := by
  obtain ⟨I,inst,F,g,f,e⟩ := a
  exact ⟨I,inst,F,g,fun i => ⟨h _ (f i).1,(f i).2⟩,e⟩

theorem bySquares.span (a : bySquares p c) : zL ℝ ∈ squaresSpan (liftable p) := by
  obtain ⟨I,inst,F,g,f,e⟩ := a
  rw [←e]
  exact sumInto (fun i => And.intro (f i).2.1.rational (f i).1) _

theorem effective.positive (a : effective p) : zL ℝ ∈ KSGram.positive (liftable p) := by
  obtain ⟨I,inst,F,g,f,e⟩ := a
  exact ⟨I,inst,F,fun i => (g i:ℝ),fun i => ⟨(f i).2.1.rational,(f i).1⟩,
    fun i => by change 0 ≤ (g i:ℝ); exact_mod_cast (f i).2.2.le,e.symm⟩

theorem byRescaling (hp : homogeneous p) {I : Type} [Fintype I] {F : I → M ℝ}
    {w : I → ℚ} (t : ∀ i, QLine (F i)) (k : ∀ i, p (F i))
    (q : ∀ i r, 0 < r → c (w i * r))
    (s : (∑ i, (w i:ℝ) • sq4 (F i)) = zL ℝ) : bySquares p c := by
  choose Y r a b d e using fun i => rescale (t i) hp (k i)
  refine ⟨I,inferInstance,Y,fun i => w i * r i,fun i => ⟨a i,b i,q _ _ (d i)⟩,?_⟩
  rw [←s]
  exact sum_congr rfl fun i _ => by rw [e,Rat.cast_mul,smul_smul]

variable {u v w : V6}

theorem Ortho.overIntegral (o : Ortho u v) (a : QRay u) (b : QRay v) :
    effective (over (pairSpace u v)) := by
  refine byRescaling (w:=fun i => (weights i:ℚ)) (over.scaleClosed _) (qPieces a b)
    o.unrestricted.1 ?_ ?_
  · intro i r hr
    exact mul_pos (by exact_mod_cast weightsPos i) hr
  simpa only [Rat.cast_natCast] using o.decomposition

theorem Ortho.fixedIntegral (o : Ortho u v) (a : QRay u) (b : QRay v) :
    effective (fixed (pairSpace u v)) :=
  bySquares.weaken (o.overIntegral a b) fun _ h => h.restrict

theorem Triple.fixedIntegral (t : Triple u v w) (a : QRay u) (b : QRay v) (d : QRay w) :
    signed (fixed (triSpace u v w)) := by
  refine byRescaling (w:=fun i => (coeffPair i:ℚ)) (fixed.scaleClosed _) (qShifted a b d)
    t.commonShifted (fun _ _ _ => trivial) ?_
  simpa only [Rat.cast_intCast] using t.shiftCost

end
end KSGram
