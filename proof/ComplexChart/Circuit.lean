module

public import MatrixCertificates.MultiplicationRank32Membership

/-! Extend the legacy raw chart budget proofs to complex coefficients. Membership works over every field. -/
@[expose] public section
namespace MultiplicationBudget.ComplexChart
open Filter Topology Polynomial MultiplicationBudget.Rank32
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

private structure BPoly where
  val : ℂ[X]
  cap : ℕ
  bound : val.natDegree ≤ cap
private instance : One BPoly := ⟨⟨1,0,by simp⟩⟩
private instance : Add BPoly := ⟨fun a b=>⟨a.val+b.val,max a.cap b.cap,
  (natDegree_add_le ..).trans (max_le_max a.bound b.bound)⟩⟩
private instance : Mul BPoly := ⟨fun a b=>⟨a.val*b.val,a.cap+b.cap,
  (natDegree_mul_le ..).trans (Nat.add_le_add a.bound b.bound)⟩⟩

private structure Budget where
  n : ℕ
  deriving DecidableEq
private instance : One Budget := ⟨⟨0⟩⟩
private instance : Add Budget := ⟨fun a b=>⟨max a.n b.n⟩⟩
private instance : Mul Budget := ⟨fun a b=>⟨a.n+b.n⟩⟩
private def level (x : BPoly) : Budget := ⟨x.cap⟩
private theorem no_overflow (s : Shape) : (wire s (fun _=>(⟨0⟩:Budget)) ⟨1⟩).n=32 := by
  cases s <;> decide +kernel

theorem wire_degree (s : Shape) (p : Fin 35 → ℂ) :
    (wire s (fun k=>C (p k)) X).natDegree ≤ 32 := by
  let co (k : Fin 35) : BPoly := ⟨C (p k),0,by simp⟩
  let x : BPoly := ⟨X,1,by simp⟩
  have val := wire_map s BPoly.val (fun _ _=>rfl) (fun _ _=>rfl) co x
  change (wire s co x).val = wire s (fun k=>C (p k)) X at val
  have e := wire_map s level (fun _ _=>rfl) (fun _ _=>rfl) co x
  have cap : (wire s co x).cap = 32 := by
    change (level (wire s co x)).n = 32
    rw [e]
    exact no_overflow s
  simpa only [val,cap] using (wire s co x).bound


variable {K : Type*} [Field K]

private theorem addGate {V : Space K} {a b p : K[X]} {n : ℕ}
    (ha : a ∈ V) (hb : b ∈ V)
    (rest : ∀ W : Space K, V ≤ W → a*b ∈ W → Computes W n p) : Computes V (n+1) p :=
  .gate ha hb (rest _ le_sup_left (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))))

private theorem scaled {V : Space K} (v : K) {p : K[X]} (h : p∈V) : C v*p∈V := by
  simpa only [←smul_eq_C_mul] using V.smul_mem v h

local macro "chartAvailable" : tactic => `(tactic| repeat' first | assumption | apply Submodule.add_mem | apply scaled)

private theorem computes_square16 (p : Fin 35 → K) :
    Computes (inputs K) 6 (wire .square16 (fun j=>C (p j)) X) := by
  let q2 : K[X] := ((X : K[X]))*((X : K[X]))
  let q3 : K[X] := (q2 + C (p 0)*(X : K[X]))*(q2 + C (p 1)*(X : K[X]))
  let q4 : K[X] := (q3 + C (p 2)*(X : K[X]) + C (p 3)*q2)*(q3 + C (p 4)*(X : K[X]) + C (p 5)*q2)
  let q5 : K[X] := (q3 + C (p 6)*(X : K[X]) + C (p 7)*q2)*(q4 + C (p 8)*(X : K[X]) + C (p 9)*q2 + C (p 10)*q3)
  let q6 : K[X] := (q3 + C (p 11)*(X : K[X]) + C (p 12)*q2)*(q5 + C (p 13)*(X : K[X]) + C (p 14)*q2 + C (p 15)*q3 + C (p 16)*q4)
  let q7 : K[X] := (q6 + C (p 17)*(X : K[X]) + C (p 18)*q2 + C (p 19)*q3 + C (p 20)*q4 + C (p 21)*q5)*(q6 + C (p 22)*(X : K[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5)
  change Computes _ 6 (C (p 27) + C (p 28)*(X : K[X]) + C (p 29)*q2 + C (p 30)*q3 + C (p 31)*q4 + C (p 32)*q5 + C (p 33)*q6 + C (p 34)*q7)
  have h0_0 : (1 : K[X]) ∈ inputs K := Submodule.subset_span (by simp)
  have h0_1 : (X : K[X]) ∈ inputs K := Submodule.subset_span (by simp)
  apply addGate (a:=(X : K[X])) (b:=(X : K[X])) (by chartAvailable) (by chartAvailable)
  intro W1 le1 h1_2
  change q2 ∈ W1 at h1_2
  have h1_0 : (1 : K[X]) ∈ W1 := le1 h0_0
  have h1_1 : (X : K[X]) ∈ W1 := le1 h0_1
  apply addGate (a:=q2 + C (p 0)*(X : K[X])) (b:=q2 + C (p 1)*(X : K[X])) (by chartAvailable) (by chartAvailable)
  intro W2 le2 h2_3
  change q3 ∈ W2 at h2_3
  have h2_0 : (1 : K[X]) ∈ W2 := le2 h1_0
  have h2_1 : (X : K[X]) ∈ W2 := le2 h1_1
  have h2_2 : q2 ∈ W2 := le2 h1_2
  apply addGate (a:=q3 + C (p 2)*(X : K[X]) + C (p 3)*q2) (b:=q3 + C (p 4)*(X : K[X]) + C (p 5)*q2) (by chartAvailable) (by chartAvailable)
  intro W3 le3 h3_4
  change q4 ∈ W3 at h3_4
  have h3_0 : (1 : K[X]) ∈ W3 := le3 h2_0
  have h3_1 : (X : K[X]) ∈ W3 := le3 h2_1
  have h3_2 : q2 ∈ W3 := le3 h2_2
  have h3_3 : q3 ∈ W3 := le3 h2_3
  apply addGate (a:=q3 + C (p 6)*(X : K[X]) + C (p 7)*q2) (b:=q4 + C (p 8)*(X : K[X]) + C (p 9)*q2 + C (p 10)*q3) (by chartAvailable) (by chartAvailable)
  intro W4 le4 h4_5
  change q5 ∈ W4 at h4_5
  have h4_0 : (1 : K[X]) ∈ W4 := le4 h3_0
  have h4_1 : (X : K[X]) ∈ W4 := le4 h3_1
  have h4_2 : q2 ∈ W4 := le4 h3_2
  have h4_3 : q3 ∈ W4 := le4 h3_3
  have h4_4 : q4 ∈ W4 := le4 h3_4
  apply addGate (a:=q3 + C (p 11)*(X : K[X]) + C (p 12)*q2) (b:=q5 + C (p 13)*(X : K[X]) + C (p 14)*q2 + C (p 15)*q3 + C (p 16)*q4) (by chartAvailable) (by chartAvailable)
  intro W5 le5 h5_6
  change q6 ∈ W5 at h5_6
  have h5_0 : (1 : K[X]) ∈ W5 := le5 h4_0
  have h5_1 : (X : K[X]) ∈ W5 := le5 h4_1
  have h5_2 : q2 ∈ W5 := le5 h4_2
  have h5_3 : q3 ∈ W5 := le5 h4_3
  have h5_4 : q4 ∈ W5 := le5 h4_4
  have h5_5 : q5 ∈ W5 := le5 h4_5
  apply addGate (a:=q6 + C (p 17)*(X : K[X]) + C (p 18)*q2 + C (p 19)*q3 + C (p 20)*q4 + C (p 21)*q5) (b:=q6 + C (p 22)*(X : K[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5) (by chartAvailable) (by chartAvailable)
  intro W6 le6 h6_7
  change q7 ∈ W6 at h6_7
  have h6_0 : (1 : K[X]) ∈ W6 := le6 h5_0
  have h6_1 : (X : K[X]) ∈ W6 := le6 h5_1
  have h6_2 : q2 ∈ W6 := le6 h5_2
  have h6_3 : q3 ∈ W6 := le6 h5_3
  have h6_4 : q4 ∈ W6 := le6 h5_4
  have h6_5 : q5 ∈ W6 := le6 h5_5
  have h6_6 : q6 ∈ W6 := le6 h5_6
  have hc : C (p 27) ∈ W6 := by simpa using scaled (p 27) h6_0
  exact .finish (by chartAvailable)

private theorem computes_product20 (p : Fin 35 → K) :
    Computes (inputs K) 6 (wire .product20 (fun j=>C (p j)) X) := by
  let q2 : K[X] := ((X : K[X]))*((X : K[X]))
  let q3 : K[X] := (q2 + C (p 0)*(X : K[X]))*(q2 + C (p 1)*(X : K[X]))
  let q4 : K[X] := (q3 + C (p 2)*(X : K[X]) + C (p 3)*q2)*(q3 + C (p 4)*(X : K[X]) + C (p 5)*q2)
  let q5 : K[X] := (q3 + C (p 6)*(X : K[X]) + C (p 7)*q2)*(q4 + C (p 8)*(X : K[X]) + C (p 9)*q2 + C (p 10)*q3)
  let q6 : K[X] := (q4 + C (p 11)*(X : K[X]) + C (p 12)*q2 + C (p 13)*q3)*(q5 + C (p 14)*(X : K[X]) + C (p 15)*q2 + C (p 16)*q3 + C (p 17)*q4)
  let q7 : K[X] := (q5 + C (p 18)*(X : K[X]) + C (p 19)*q2 + C (p 20)*q3 + C (p 21)*q4)*(q6 + C (p 22)*(X : K[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5)
  change Computes _ 6 (C (p 27) + C (p 28)*(X : K[X]) + C (p 29)*q2 + C (p 30)*q3 + C (p 31)*q4 + C (p 32)*q5 + C (p 33)*q6 + C (p 34)*q7)
  have h0_0 : (1 : K[X]) ∈ inputs K := Submodule.subset_span (by simp)
  have h0_1 : (X : K[X]) ∈ inputs K := Submodule.subset_span (by simp)
  apply addGate (a:=(X : K[X])) (b:=(X : K[X])) (by chartAvailable) (by chartAvailable)
  intro W1 le1 h1_2
  change q2 ∈ W1 at h1_2
  have h1_0 : (1 : K[X]) ∈ W1 := le1 h0_0
  have h1_1 : (X : K[X]) ∈ W1 := le1 h0_1
  apply addGate (a:=q2 + C (p 0)*(X : K[X])) (b:=q2 + C (p 1)*(X : K[X])) (by chartAvailable) (by chartAvailable)
  intro W2 le2 h2_3
  change q3 ∈ W2 at h2_3
  have h2_0 : (1 : K[X]) ∈ W2 := le2 h1_0
  have h2_1 : (X : K[X]) ∈ W2 := le2 h1_1
  have h2_2 : q2 ∈ W2 := le2 h1_2
  apply addGate (a:=q3 + C (p 2)*(X : K[X]) + C (p 3)*q2) (b:=q3 + C (p 4)*(X : K[X]) + C (p 5)*q2) (by chartAvailable) (by chartAvailable)
  intro W3 le3 h3_4
  change q4 ∈ W3 at h3_4
  have h3_0 : (1 : K[X]) ∈ W3 := le3 h2_0
  have h3_1 : (X : K[X]) ∈ W3 := le3 h2_1
  have h3_2 : q2 ∈ W3 := le3 h2_2
  have h3_3 : q3 ∈ W3 := le3 h2_3
  apply addGate (a:=q3 + C (p 6)*(X : K[X]) + C (p 7)*q2) (b:=q4 + C (p 8)*(X : K[X]) + C (p 9)*q2 + C (p 10)*q3) (by chartAvailable) (by chartAvailable)
  intro W4 le4 h4_5
  change q5 ∈ W4 at h4_5
  have h4_0 : (1 : K[X]) ∈ W4 := le4 h3_0
  have h4_1 : (X : K[X]) ∈ W4 := le4 h3_1
  have h4_2 : q2 ∈ W4 := le4 h3_2
  have h4_3 : q3 ∈ W4 := le4 h3_3
  have h4_4 : q4 ∈ W4 := le4 h3_4
  apply addGate (a:=q4 + C (p 11)*(X : K[X]) + C (p 12)*q2 + C (p 13)*q3) (b:=q5 + C (p 14)*(X : K[X]) + C (p 15)*q2 + C (p 16)*q3 + C (p 17)*q4) (by chartAvailable) (by chartAvailable)
  intro W5 le5 h5_6
  change q6 ∈ W5 at h5_6
  have h5_0 : (1 : K[X]) ∈ W5 := le5 h4_0
  have h5_1 : (X : K[X]) ∈ W5 := le5 h4_1
  have h5_2 : q2 ∈ W5 := le5 h4_2
  have h5_3 : q3 ∈ W5 := le5 h4_3
  have h5_4 : q4 ∈ W5 := le5 h4_4
  have h5_5 : q5 ∈ W5 := le5 h4_5
  apply addGate (a:=q5 + C (p 18)*(X : K[X]) + C (p 19)*q2 + C (p 20)*q3 + C (p 21)*q4) (b:=q6 + C (p 22)*(X : K[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5) (by chartAvailable) (by chartAvailable)
  intro W6 le6 h6_7
  change q7 ∈ W6 at h6_7
  have h6_0 : (1 : K[X]) ∈ W6 := le6 h5_0
  have h6_1 : (X : K[X]) ∈ W6 := le6 h5_1
  have h6_2 : q2 ∈ W6 := le6 h5_2
  have h6_3 : q3 ∈ W6 := le6 h5_3
  have h6_4 : q4 ∈ W6 := le6 h5_4
  have h6_5 : q5 ∈ W6 := le6 h5_5
  have h6_6 : q6 ∈ W6 := le6 h5_6
  have hc : C (p 27) ∈ W6 := by simpa using scaled (p 27) h6_0
  exact .finish (by chartAvailable)

private theorem computes_product24 (p : Fin 35 → K) :
    Computes (inputs K) 6 (wire .product24 (fun j=>C (p j)) X) := by
  let q2 : K[X] := ((X : K[X]))*((X : K[X]))
  let q3 : K[X] := (q2 + C (p 0)*(X : K[X]))*(q2 + C (p 1)*(X : K[X]))
  let q4 : K[X] := (q3 + C (p 2)*(X : K[X]) + C (p 3)*q2)*(q3 + C (p 4)*(X : K[X]) + C (p 5)*q2)
  let q5 : K[X] := (q3 + C (p 6)*(X : K[X]) + C (p 7)*q2)*(q4 + C (p 8)*(X : K[X]) + C (p 9)*q2 + C (p 10)*q3)
  let q6 : K[X] := (q5 + C (p 11)*(X : K[X]) + C (p 12)*q2 + C (p 13)*q3 + C (p 14)*q4)*(q5 + C (p 15)*(X : K[X]) + C (p 16)*q2 + C (p 17)*q3 + C (p 18)*q4)
  let q7 : K[X] := (q4 + C (p 19)*(X : K[X]) + C (p 20)*q2 + C (p 21)*q3)*(q6 + C (p 22)*(X : K[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5)
  change Computes _ 6 (C (p 27) + C (p 28)*(X : K[X]) + C (p 29)*q2 + C (p 30)*q3 + C (p 31)*q4 + C (p 32)*q5 + C (p 33)*q6 + C (p 34)*q7)
  have h0_0 : (1 : K[X]) ∈ inputs K := Submodule.subset_span (by simp)
  have h0_1 : (X : K[X]) ∈ inputs K := Submodule.subset_span (by simp)
  apply addGate (a:=(X : K[X])) (b:=(X : K[X])) (by chartAvailable) (by chartAvailable)
  intro W1 le1 h1_2
  change q2 ∈ W1 at h1_2
  have h1_0 : (1 : K[X]) ∈ W1 := le1 h0_0
  have h1_1 : (X : K[X]) ∈ W1 := le1 h0_1
  apply addGate (a:=q2 + C (p 0)*(X : K[X])) (b:=q2 + C (p 1)*(X : K[X])) (by chartAvailable) (by chartAvailable)
  intro W2 le2 h2_3
  change q3 ∈ W2 at h2_3
  have h2_0 : (1 : K[X]) ∈ W2 := le2 h1_0
  have h2_1 : (X : K[X]) ∈ W2 := le2 h1_1
  have h2_2 : q2 ∈ W2 := le2 h1_2
  apply addGate (a:=q3 + C (p 2)*(X : K[X]) + C (p 3)*q2) (b:=q3 + C (p 4)*(X : K[X]) + C (p 5)*q2) (by chartAvailable) (by chartAvailable)
  intro W3 le3 h3_4
  change q4 ∈ W3 at h3_4
  have h3_0 : (1 : K[X]) ∈ W3 := le3 h2_0
  have h3_1 : (X : K[X]) ∈ W3 := le3 h2_1
  have h3_2 : q2 ∈ W3 := le3 h2_2
  have h3_3 : q3 ∈ W3 := le3 h2_3
  apply addGate (a:=q3 + C (p 6)*(X : K[X]) + C (p 7)*q2) (b:=q4 + C (p 8)*(X : K[X]) + C (p 9)*q2 + C (p 10)*q3) (by chartAvailable) (by chartAvailable)
  intro W4 le4 h4_5
  change q5 ∈ W4 at h4_5
  have h4_0 : (1 : K[X]) ∈ W4 := le4 h3_0
  have h4_1 : (X : K[X]) ∈ W4 := le4 h3_1
  have h4_2 : q2 ∈ W4 := le4 h3_2
  have h4_3 : q3 ∈ W4 := le4 h3_3
  have h4_4 : q4 ∈ W4 := le4 h3_4
  apply addGate (a:=q5 + C (p 11)*(X : K[X]) + C (p 12)*q2 + C (p 13)*q3 + C (p 14)*q4) (b:=q5 + C (p 15)*(X : K[X]) + C (p 16)*q2 + C (p 17)*q3 + C (p 18)*q4) (by chartAvailable) (by chartAvailable)
  intro W5 le5 h5_6
  change q6 ∈ W5 at h5_6
  have h5_0 : (1 : K[X]) ∈ W5 := le5 h4_0
  have h5_1 : (X : K[X]) ∈ W5 := le5 h4_1
  have h5_2 : q2 ∈ W5 := le5 h4_2
  have h5_3 : q3 ∈ W5 := le5 h4_3
  have h5_4 : q4 ∈ W5 := le5 h4_4
  have h5_5 : q5 ∈ W5 := le5 h4_5
  apply addGate (a:=q4 + C (p 19)*(X : K[X]) + C (p 20)*q2 + C (p 21)*q3) (b:=q6 + C (p 22)*(X : K[X]) + C (p 23)*q2 + C (p 24)*q3 + C (p 25)*q4 + C (p 26)*q5) (by chartAvailable) (by chartAvailable)
  intro W6 le6 h6_7
  change q7 ∈ W6 at h6_7
  have h6_0 : (1 : K[X]) ∈ W6 := le6 h5_0
  have h6_1 : (X : K[X]) ∈ W6 := le6 h5_1
  have h6_2 : q2 ∈ W6 := le6 h5_2
  have h6_3 : q3 ∈ W6 := le6 h5_3
  have h6_4 : q4 ∈ W6 := le6 h5_4
  have h6_5 : q5 ∈ W6 := le6 h5_5
  have h6_6 : q6 ∈ W6 := le6 h5_6
  have hc : C (p 27) ∈ W6 := by simpa using scaled (p 27) h6_0
  exact .finish (by chartAvailable)

theorem wire_computes (s : Shape) (p : Fin 35 → K) :
    Computes (inputs K) 6 (wire s (fun j=>C (p j)) X) := by
  cases s
  · exact computes_square16 _
  · exact computes_product20 _
  · exact computes_product24 _

end
end MultiplicationBudget.ComplexChart
