import KSFullLocalArrows

namespace KSLocal
variable {I K : Type*} [Fintype I] [DecidableEq I] [Ring K]

def inP (F G : PairBox I K) := cup₁ F + cup₄ G
def inP' (F G : PairBox I K) := cup₄ F + cup₁ G

def toTwo (P P' : FourBox I K) := cap₂ P - cap₂ P'
def toThree (P P' : FourBox I K) := cap₃ P - cap₃ P'

omit [Fintype I] in
theorem low (t : K) :
    let F := t • (1:PairBox I K)
    inP F (-F) = 0 ∧ inP' F (-F) = 0 := by
  simp only [inP,inP',cup₁_neg,cup₄_neg,initial,add_neg_cancel,and_self]

theorem center (F G : PairBox I K) :
    toTwo (inP F G) (inP' F G) = 0 ∧ toThree (inP F G) (inP' F G) = 0 := by
  simp only [inP,inP',toTwo,toThree,cap₂_add,cap₃_add,(mixed F).1,(mixed F).2.1,
      (mixed F).2.2.1,(mixed F).2.2.2,(mixed G).1,(mixed G).2.1,(mixed G).2.2.1,
      (mixed G).2.2.2,sub_self,and_self]

omit [DecidableEq I] in
theorem high (P P' : FourBox I K) :
    last (toTwo P P') - last (toThree P P') = 0 := by
  rw [toTwo,toThree,last_sub,last_sub,finalPair,finalPair,sub_self]

structure State (I K : Type*) where
  r : K
  b₁ : PairBox I K
  b₄ : PairBox I K
  p : FourBox I K
  p' : FourBox I K
  b₂ : PairBox I K
  b₃ : PairBox I K
  r' : K

instance : Zero (State I K) := ⟨⟨0,0,0,0,0,0,0,0⟩⟩

def arrows (x : State I K) : State I K :=
  ⟨0,x.r • (1:PairBox I K),-(x.r • (1:PairBox I K)),inP x.b₁ x.b₄,inP' x.b₁ x.b₄,
     toTwo x.p x.p',toThree x.p x.p',last x.b₂ - last x.b₃⟩

/-- The eight local fibre maps after using compatible frames on the
respective crossings. No joint global trivialization is needed. -/
theorem localSquare (x : State I K) : arrows (arrows x) = 0 := by
  have h := low (I:=I) x.r
  have m := center x.b₁ x.b₄
  simp only [arrows,h.1,h.2,m.1,m.2,high,zero_smul,neg_zero]
  rfl

theorem unitEntries [Nontrivial K] (i : I) :
    ∃ a : PairBox I K, a ≠ 0 ∧ last a = 1 ∧
        cap₂ (cup₁ a) = a ∧ cap₃ (cup₄ a) = a ∧ cup₁ a ≠ 0 ∧ cup₄ a ≠ 0 := by
  let a : PairBox I K := Matrix.of fun s t => if i=s ∧ i=t then 1 else 0
  have e : a i i = 1 := by simp [a]
  refine ⟨a,?_,?_, (mixed a).1, (mixed a).2.2.2,?_,?_⟩
  · intro z
    rw [z,Matrix.zero_apply] at e
    exact zero_ne_one e
  · simp [a,last]
  · intro q
    have b : cup₁ a i i i i = 1 := by simp [cup₁,e]
    rw [q] at b
    exact zero_ne_one b
  · intro q
    have b : cup₄ a i i i i = 1 := by simp [cup₄,e]
    rw [q] at b
    exact zero_ne_one b

end KSLocal
