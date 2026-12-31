import ArbitraryTests

/-!
Every assignment to tests of at most k binary linear observations with
simultaneous additive realizations on windows of size k+1 has a unique
additive extension to the integral lattice of tests. No assumption on
torsion in the target is made.
-/

namespace BitWindows.Bits
variable {W X Y J I : Type*} [AddCommGroup W] [AddCommGroup Y]
  {B : Bits W X} {k : ℕ} {v : (X → ℤ) → Y}

def lattice (B : Bits W X) (k : ℕ) : AddSubgroup (X → ℤ) :=
  AddSubgroup.closure {f | B.Test k f}

def ofTest {f : X → ℤ} (ht : B.Test k f) : B.lattice k :=
  ⟨f,AddSubgroup.subset_closure ht⟩

theorem uniqueOnTests {F G : B.lattice k →+ Y}
    (agree : ∀ f : X → ℤ, ∀ h : B.Test k f, F (ofTest h) = G (ofTest h)) : F = G := by
  apply DFunLike.ext
  rintro ⟨f,hf⟩
  change f ∈ AddSubgroup.closure {g | B.Test k g} at hf
  refine AddSubgroup.closure_induction
    (p := fun g h => F ⟨g,h⟩ = G ⟨g,h⟩) (fun g h => agree g h) ?_ ?_ ?_ hf
  · change F 0 = G 0
    rw [map_zero,map_zero]
  · intro a b ha hb hi hj
    change F (⟨a,ha⟩ + ⟨b,hb⟩) = G (⟨a,ha⟩ + ⟨b,hb⟩)
    rw [map_add,map_add,hi,hj]
  · intro a ha hi
    change F (-⟨a,ha⟩) = G (-⟨a,ha⟩)
    rw [map_neg,map_neg,hi]

variable [Fintype J] [DecidableEq J] {b : J → W}

theorem inGraph (hk : 1 ≤ k) (h : B.Common v k)
    (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum) (hr : B.realizes b)
    {f : X → ℤ} (hf : B.Test k f) :
    pair v f ∈ words (B.frame k (pair v) b) := by
  obtain ⟨x₀,_⟩ := hr ∅
  refine fromMonomials x₀ h _ ?_ hf
  intro u hu
  rw [← B.short k (pair v) hu]
  exact normalForm hk (pairLocal (toCoherent h)) b gen _ (oneWord _) u

theorem graphValue (hk : 1 ≤ k) (hr : B.realizes b)
    {f : X → ℤ} {x y : Y}
    (hx : (f,x) ∈ words (B.frame k (pair v) b))
    (hy : (f,y) ∈ words (B.frame k (pair v) b)) : x = y := by
  have h := (words (B.frame k (pair v) b)).sub_mem hx hy
  exact sub_eq_zero.mp (reflectsZero hk hr v h (sub_self f))

theorem hasValue (hk : 1 ≤ k) (h : B.Common v k)
    (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum) (hr : B.realizes b)
    (f : B.lattice k) :
    ∃ y : Y, (f.val,y) ∈ words (B.frame k (pair v) b) := by
  let P := words (B.frame k (pair v) b)
  obtain ⟨f,hf⟩ := f
  change f ∈ AddSubgroup.closure {g | B.Test k g} at hf
  refine AddSubgroup.closure_induction (p := fun g _ => ∃ y : Y, (g,y) ∈ P)
    (fun g hg => ⟨v g,inGraph hk h gen hr hg⟩) ⟨0,P.zero_mem⟩ ?_ ?_ hf
  · rintro a b _ _ ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,P.add_mem hx hy⟩
  · rintro a _ ⟨x,hx⟩
    exact ⟨-x,P.neg_mem hx⟩

theorem localToGlobal (hk : 1 ≤ k) (h : B.Common v k)
    (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum) (hr : B.realizes b) :
    ∃! F : B.lattice k →+ Y, ∀ f : X → ℤ, ∀ ht : B.Test k f, F (ofTest ht) = v f := by
  choose g hg using hasValue hk h gen hr
  have add : ∀ x y, g (x+y) = g x + g y := by
    intro x y
    exact graphValue hk hr (hg (x+y)) ((words _).add_mem (hg x) (hg y))
  let F : B.lattice k →+ Y := AddMonoidHom.mk' g add
  have hf : ∀ f : X → ℤ, ∀ ht : B.Test k f, F (ofTest ht) = v f :=
    fun _ ht => graphValue hk hr (hg (ofTest ht)) (inGraph hk h gen hr ht)
  exact ⟨F,hf,fun _ hG => uniqueOnTests (fun f ht => (hG f ht).trans (hf f ht).symm)⟩

theorem relation [Fintype I] (hk : 1 ≤ k) (h : B.Common v k)
    (gen : ∀ a : W, ∃ l : List J, a = (l.map b).sum) (hr : B.realizes b)
    (f : I → X → ℤ) (hf : ∀ i, B.Test k (f i)) (z : I → ℤ)
    (hz : ∑ i, z i • f i = 0) : ∑ i, z i • v (f i) = 0 := by
  obtain ⟨F,hF,_⟩ := localToGlobal hk h gen hr
  have hl : ∑ i, z i • ofTest (hf i) = 0 := by
    apply Subtype.ext
    change (B.lattice k).subtype (∑ i, z i • ofTest (hf i)) = (B.lattice k).subtype 0
    rw [map_sum, map_zero]
    simp only [map_zsmul]
    exact hz
  have r := congrArg F hl
  rw [map_sum,map_zero] at r
  simp only [map_zsmul,hF] at r
  exact r

end BitWindows.Bits
