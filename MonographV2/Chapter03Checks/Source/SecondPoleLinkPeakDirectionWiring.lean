import SecondPoleLinkPeakDirectionPins
import SecondPoleLinkPeakDirectionRequirements

/- Both a specialization and its inverse lookup are checked. The last
coordinate may be reserved for the inverse of an explicitly tested gap. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

structure Wiring (n : ℕ) where
  slot : Fin 11→Fin (n+2)
  back : ℕ→Fin 11
  limit : ℕ

variable {n : ℕ}

def Wiring.sane (p : Wiring n) (k : Key) (i : Fin 11) : Bool :=
  match pins k i with
  | .zero => decide (p.slot i=0)
  | .one => decide (p.slot i=1)
  | .free => decide (2≤(p.slot i).val ∧ (p.slot i).val-2<p.limit ∧ p.back ((p.slot i).val-2)=i)

def Wiring.valid (p : Wiring n) (k : Key) := decide (∀ i,p.sane k i=true)

def Wiring.ok (p : Wiring n) (k : Key) (fuel : ℕ) (rows : List (Fin 11)) (raw : List ℕ) : Bool :=
  p.valid k && rows.all (fun i=>Balanced.digitCheck p.slot (face k.mode i)) &&
  decide (rows.map (fun i=>Balanced.packedRow p.slot (face k.mode i))=
    raw.map (fun u=>Ninth.scaledArchive (unpackSPoly fuel u)))

variable {K : Type} [Field K] {x : Fin 11→K}

def Wiring.data (p : Wiring n) (x : Fin 11→K) (t : K) (j : ℕ) :=
  if j<p.limit then x (p.back j) else t

theorem Wiring.recover (p : Wiring n) {k : Key} (b : p.valid k=true)
    (h : Marked k x) (t : K) :
    Ninth.chartVal (n:=n) (p.data x t) ∘ p.slot=x := by
  funext i
  have a := (of_decide_eq_true b : ∀ j,p.sane k j=true) i
  have e := h.place i
  unfold Wiring.sane at a
  rw [Function.comp_apply]
  cases m : pins k i with
  | zero =>
    rw [m,decide_eq_true_eq] at a
    rw [m] at e
    rw [a,show x i=0 from e]
    simp [Ninth.chartVal]
  | one =>
    rw [m,decide_eq_true_eq] at a
    rw [m] at e
    rw [a,show x i=1 from e]
    simp [Ninth.chartVal]
  | free =>
    rw [m,decide_eq_true_eq] at a
    have ne : (p.slot i).val≠0 := by omega
    have ne' : (p.slot i).val≠1 := by omega
    simp [Ninth.chartVal,ne,ne',Wiring.data,a.2.1,a.2.2]

variable [CharP K 31] {p : Wiring n} {k : Key} {fuel : ℕ} {rows : List (Fin 11)} {raw : List ℕ}

theorem Wiring.row (b : p.ok k fuel rows raw=true) (h : Marked k x) (t : K) :
    ∀ u∈raw,evalSPoly n (p.data x t) (unpackSPoly fuel u)=0 := by
  simp only [Wiring.ok,Bool.and_eq_true,decide_eq_true_eq] at b
  intro u hu
  have a := List.mem_map_of_mem (f:=fun v=>Ninth.scaledArchive (unpackSPoly fuel v)) hu
  rw [←b.2] at a
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp a
  apply Balanced.packed_archive_zero p.slot (face k.mode i) _ _ (List.all_eq_true.mp b.1.2 i hi) eq
  rw [Wiring.recover p b.1.1 h,h.system]

theorem Wiring.stop (b : p.ok k fuel rows raw=true)
    (r : Pending.excludes n fuel raw) (h : Marked k x) : False := by
  let _ : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  exact r (p.data x 0) (Wiring.row b h 0)

#print axioms Wiring.sane
#print axioms Wiring.valid
#print axioms Wiring.ok
#print axioms Wiring.data
#print axioms Wiring.recover
#print axioms Wiring.row
#print axioms Wiring.stop
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
