module

public import OriginalBlocks.Final

@[expose] public section
namespace MultiplicationBudget.OriginalIndex
open Finset MeasureTheory ActivationBudget ActivationPartition OriginalOuter WideWeightedActivation
noncomputable section

/-- The paper's actual index set 1,...,g. -/
def indices (g : ℕ) : Finset ℕ := Icc 1 g

lemma reverse_mem (g i : ℕ) (hi : i ∈ range g) : g-i ∈ indices g := by
  rw [mem_range] at hi
  rw [indices,mem_Icc]
  omega

lemma forward_mem (g i : ℕ) (hi : i ∈ indices g) : g-i ∈ range g := by
  rw [indices,mem_Icc] at hi
  rw [mem_range]
  omega

@[to_additive]
lemma reverse_prod {M : Type*} [CommMonoid M] (g : ℕ) (f : ℕ → M) :
    ∏ i ∈ range g, f (g-i) = ∏ j ∈ indices g, f j := by
  apply prod_bij (fun i _ => g-i)
  · exact reverse_mem g
  · intro a ha b hb he
    rw [mem_range] at ha hb
    omega
  · intro b hb
    refine ⟨g-b,forward_mem g b hb,?_⟩
    rw [indices,mem_Icc] at hb
    omega
  · intros
    rfl

def sourceUnionOne (g : ℕ) (G : ℕ → Finset ℕ) := (indices g).biUnion G

lemma union_reverse (g : ℕ) (G : ℕ → Finset ℕ) :
    sourceUnion g (fun i => G (g-i)) = sourceUnionOne g G := by
  classical
  ext z
  simp only [sourceUnion,sourceUnionOne,mem_biUnion]
  constructor
  · rintro ⟨i,hi,hz⟩
    exact ⟨g-i,reverse_mem g i hi,hz⟩
  · rintro ⟨i,hi,hz⟩
    refine ⟨g-i,forward_mem g i hi,?_⟩
    have he : g-(g-i)=i := by
      rw [indices,mem_Icc] at hi
      omega
    simpa only [he] using hz

lemma disjoint_reverse (g : ℕ) (G : ℕ → Finset ℕ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G) :
    (↑(range g) : Set ℕ).PairwiseDisjoint (fun i => G (g-i)) := by
  intro i hi j hj hij
  change i ∈ range g at hi
  change j ∈ range g at hj
  apply hd (reverse_mem g i hi) (reverse_mem g j hj)
  rw [mem_range] at hi hj
  omega

lemma total_card (g : ℕ) (G : ℕ → Finset ℕ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G) :
    (sourceUnionOne g G).card = ∑ i ∈ indices g, (G i).card :=
  card_biUnion hd

def normalizerOne (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) : ℝ :=
    ∑ i ∈ indices g, ((G i).card:ℝ)*logTwo (L i)

def lambdaOne (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (z : ℕ) : ℝ :=
    (∑ i ∈ indices g, if z ∈ G i then logTwo (L i) else 0) / normalizerOne g G L

lemma normalizer_reverse (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) :
    normalizer g (fun i => G (g-i)) (fun i => L (g-i)) = normalizerOne g G L := by
  exact reverse_sum g (fun i => ((G i).card:ℝ)*logTwo (L i))

lemma lambda_reverse (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (z : ℕ) :
    lambdaWeight g (fun i => G (g-i)) (fun i => L (g-i)) z = lambdaOne g G L z := by
  unfold lambdaWeight lambdaOne sourceWeight
  rw [normalizer_reverse]
  rw [reverse_sum g (fun i => if z ∈ G i then logTwo (L i) else 0)]

lemma q1_reverse (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (K : ℝ) :
    q1 g (fun i => G (g-i)) (fun i => L (g-i)) K =
      ⌈(2:ℝ)^64*normalizerOne g G L/K⌉₊ := by
  unfold q1
  rw [normalizer_reverse]

lemma target_reverse (g : ℕ) (G : ℕ → Finset ℕ) (t : ℝ) :
    target (sourceUnion g (fun i => G (g-i))) t = target (sourceUnionOne g G) t := by
  rw [union_reverse]

def sharedProductOne (g : ℕ) (G : ℕ → Finset ℕ) (h : ℕ → ℝ) (x : ℝ) : ℝ :=
    ∏ i ∈ indices g, ‖FourierSharing.mixed (mu (G i) x) (mu (G 1) x)‖^(h i)

lemma shared_reverse (g : ℕ) (G : ℕ → Finset ℕ) (h : ℕ → ℝ) (x : ℝ)
    (hg : 0 < g) :
    sharedProduct g (fun i => G (g-i)) (fun i => h (g-i)) x =
      sharedProductOne g G h x := by
  unfold sharedProduct sharedProductOne
  dsimp only
  rw [show g-(g-1)=1 by omega]
  exact reverse_prod g (fun i => ‖FourierSharing.mixed (mu (G i) x) (mu (G 1) x)‖^(h i))

lemma integral_reverse (g : ℕ) (G : ℕ → Finset ℕ) (h : ℕ → ℝ) (hg : 0 < g) :
    (∫ x in Set.Icc (0:ℝ) 1, sharedProduct g (fun i => G (g-i)) (fun i => h (g-i)) x) =
      ∫ x in Set.Icc (0:ℝ) 1, sharedProductOne g G h x := by
  simp_rw [shared_reverse g G h _ hg]

/-- The original one-based WEIGHTED-FOURIER inequality (1), with
unmodified source 1 shared, L_g >= 2, and decreasing L_i.
No g positivity hypothesis is needed: the union size implies it. -/
theorem weighted_fourier_one (g : ℕ) (G : ℕ → Finset ℕ) (L h : ℕ → ℝ) (n : ℝ)
    (hd : (↑(indices g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnionOne g G).card:ℝ))
    (hpos : ∀ z ∈ sourceUnionOne g G, 0 < z)
    (hbase : 2 ≤ L g)
    (hstep : ∀ i, 1 ≤ i → i < g → (3/2:ℝ)*L (i+1) ≤ L i)
    (hsize : ∀ i ∈ indices g, L i*(n/logTwo n)/2 ≤ ((G i).card:ℝ) ∧
      ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n))
    (hh : ∀ i ∈ indices g, (2:ℝ)^71*L i*logTwo (L i) ≤ h i) :
    (∫ x in Set.Icc (0:ℝ) 1, sharedProductOne g G h x) ≤
      (2:ℝ)^62*(logTwo n/(sourceUnionOne g G).card)*(2:ℝ)^(-target (sourceUnionOne g G) (logTwo n)) := by
  have hg : 0 < g := by
    by_contra he
    have he' : g = 0 := by omega
    subst g
    simp [sourceUnionOne,indices] at hP
    linarith
  have hs : ∀ i, i+1 < g → (3/2:ℝ)*L (g-i) ≤ L (g-(i+1)) := by
    intro i hi
    have he : g-(i+1)+1 = g-i := by omega
    simpa only [he] using hstep (g-(i+1)) (by omega) (by omega)
  have h := OriginalBlocks.weighted_fourier g (fun i => G (g-i)) (fun i => L (g-i))
      (fun i => h (g-i)) n (disjoint_reverse g G hd) hn
      (by rw [union_reverse]; exact hP)
      (by rw [union_reverse]; exact hpos)
      (by simpa only [Nat.sub_zero] using hbase) hs
      (fun i hi => hsize _ (reverse_mem g i hi))
      (fun i hi => hh _ (reverse_mem g i hi))
  rwa [integral_reverse g G _ hg,union_reverse] at h

end
end MultiplicationBudget.OriginalIndex
