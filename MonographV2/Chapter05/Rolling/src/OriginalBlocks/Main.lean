module

public import OriginalBlocks.BlockCap
public import OriginalBlocks.Geometric

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset OriginalOuter ActivationPartition ActivationBudget WideWeightedActivation
noncomputable section

/-- Original sorted-block exposure argument, for the exact same q0 uniform
tuple and q1 weighted lambda tuple used in OriginalOuter.outerAtom. -/
theorem original_atom_cap (g : ℕ) (G : ℕ → Finset ℕ) (L : ℕ → ℝ) (n : ℝ) (z : ℤ)
    (hd : (↑(range g) : Set ℕ).PairwiseDisjoint G)
    (hn : 16 ≤ n) (hP : n/2 ≤ ((sourceUnion g G).card:ℝ))
    (hpos : ∀ z ∈ sourceUnion g G, 0 < z)
    (hbase : 2 ≤ L 0) (hstep : ∀ i, i+1 < g → (3/2:ℝ)*L i ≤ L (i+1))
    (hPi : ∀ i ∈ range g, ((G i).card:ℝ) ≤ 2*L i*(n/logTwo n)) :
    outerAtom g G L (n/logTwo n) z ≤
      (4/3:ℝ)*(logTwo n/(sourceUnion g G).card)*(2:ℝ)^(61-target (sourceUnion g G) (logTwo n)) := by
  classical
  let P := sourceUnion g G
  let t := logTwo n
  let K := n/t
  let T := target P t
  let a : ℕ := ⌈(P.card:ℝ)/t⌉₊
  let q := q1 g G L K
  have hn0 : 0 < n := by linarith
  have ht : 0 < t := by
    dsimp [t]
    linarith [logTwo_ge_one (by linarith : 2 ≤ n)]
  have ht1 : 1 ≤ t := logTwo_ge_one (by linarith)
  have hp : 0 < (P.card:ℝ) := by change 0 < ((sourceUnion g G).card:ℝ); linarith
  have hpa : (P.card:ℝ)/t ≤ a := Nat.le_ceil _
  have ha : 0 < a := Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hp ht) hpa)
  have hPa : a ≤ P.card := by
    apply Nat.ceil_le.mpr
    exact (div_le_iff₀ ht).mpr (by simpa using mul_le_mul_of_nonneg_left ht1 hp.le)
  let m := blockCount P a
  let lab : P → Fin m := blockLabel P a ha hPa
  let M : Fin m → ℝ := fun j => endpoint P a ha j
  let price : Fin m → ℝ := fun j => (2:ℝ)^(29+32*((j:ℝ)+1)-T)
  let v := WeightedSinc.sampleWeight (fun p : P => lambdaWeight g G L p) q
  let y := DiscreteFourier.samples (fun p : P => ((p:ℕ):ℤ)) q
  let x : P → ℤ := fun p => (p:ℕ)
  have hL : ∀ i ∈ range g, 2 ≤ L i := by
    intro i hi
    have h := source_lower L g hbase hstep i (mem_range.mp hi)
    have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ (3/2)) (n:=i)
    linarith
  have hN := normalizer_positive g G L hd hp hL
  have hv : ∀ b, 0 ≤ v b := WeightedSinc.sampleWeight_nonneg _ _ (fun p => lambda_nonneg g G L hN hL p)
  have hcard : ∀ j, (a:ℝ) ≤ (Fintype.card (fiber lab j):ℝ) := by
    intro j
    exact_mod_cast (show a ≤ Fintype.card (fiber lab j) by rw [block_card P a ha hPa j]; exact (width_bounds P a ha j).1)
  have hx : ∀ i (u : fiber lab i), 0 ≤ (x u.1:ℝ) ∧ (x u.1:ℝ) ≤ M i := by
    intro i u
    refine ⟨by positivity,?_⟩
    change (((u.1:ℕ):ℤ):ℝ) ≤ ((endpoint P a ha i):ℝ)
    exact_mod_cast block_endpoint_bound P a ha hPa i u
  have hM : ∀ i, 0 < M i := fun i => by
    change 0 < ((P.orderEmbOfFin rfl ⟨hi P a i-1,_⟩):ℝ)
    exact_mod_cast (hpos _ (P.orderEmbOfFin_mem rfl _))
  have hcap : ∀ i c, WeightedSinc.intervalMass v y c (M i) ≤ price i := by
    intro i c
    have hblock : (((sourceUnion g G) \ above (sourceUnion g G) (M i)).card:ℝ) ≤
        2*((i.val+1:ℕ):ℝ)* (⌈((sourceUnion g G).card:ℝ)/logTwo n⌉₊:ℝ) := by
      exact_mod_cast endpoint_count_cap P a ha i
    have h := WeightedSinc.original_interval_probability g (i.val+1) G L n c (M i)
      hd hn hP (hM i) hbase hstep hPi hblock
    change WeightedSinc.intervalMass v y c (M i) ≤ (2:ℝ)^(29+32*((i.val+1:ℕ):ℝ)-T) at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  have hq : 0 < q0 P.card K := Nat.cast_pos.mp
    (lt_of_lt_of_le (by dsimp [K]; positivity : 0 < (2:ℝ)^64*P.card/K) (Nat.le_ceil _))
  have hpA : 0 < (Fintype.card P:ℝ) := by rw [Fintype.card_coe]; exact hp
  cases hq' : q0 P.card K with
  | zero => omega
  | succ N =>
    have hbound := atom_label_bound (n:=N) lab x v y M price (a:ℝ) z hpA
      (Nat.cast_pos.mpr ha) hcard (fun i j he => Subtype.ext (Int.ofNat_inj.mp he))
      hx hv (fun i => by dsimp [price]; positivity) hcap
    have hweight : ∀ i, 0 ≤ blockMass lab i := blockMass_nonneg lab
    have hsum := blockMass_total lab hpA
    have hd' : ∀ i, (a:ℝ)/P.card ≤ blockMass lab i := by
      intro i
      unfold blockMass
      rw [Fintype.card_coe]
      exact div_le_div_of_nonneg_right (hcard i) hp.le
    have hqmass := exposure_exponent hn0 ht hp hP hpa
    change (2:ℝ)^63 ≤ (q0 P.card K:ℝ)*((a:ℝ)/P.card) at hqmass
    rw [hq'] at hqmass
    have hg := label_geometric (n:=N) (blockMass lab) hweight hsum ((a:ℝ)/P.card) T hd' hqmass
    have hb : outerAtom g G L K z ≤ (1/(a:ℝ))*((4/3:ℝ)*(2:ℝ)^(61-T)) := by
      unfold outerAtom
      change atom (prodWeight (WeightedSinc.sampleWeight (fun _ : P => 1/(P.card:ℝ)) (q0 P.card K)) v)
        (fun u : (Fin (q0 P.card K) → P) × (Fin q → P) => DiscreteFourier.samples x (q0 P.card K) u.1+y u.2) z ≤ _
      rw [hq']
      rw [Fintype.card_coe] at hbound
      exact hbound.trans (mul_le_mul_of_nonneg_left hg (by positivity))
    have hrec : 1/(a:ℝ) ≤ t/P.card := by
      apply (div_le_div_iff₀ (Nat.cast_pos.mpr ha) hp).mpr
      have he := (div_le_iff₀ ht).mp hpa
      linarith
    calc
      _ ≤ _ := hb
      _ ≤ (t/P.card)*((4/3:ℝ)*(2:ℝ)^(61-T)) :=
        mul_le_mul_of_nonneg_right hrec (by positivity)
      _ = _ := by ring

end
end MultiplicationBudget.OriginalBlocks
