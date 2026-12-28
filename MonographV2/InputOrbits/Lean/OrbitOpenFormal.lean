import OrbitOpenProgram

/-! One rank certificate simultaneously controls the affine change and the leading coefficient. -/
namespace MF25.FullOrbit.Recipe
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1300000

theorem open_of_rank {r h k : ℕ} {s : Recipe (r+1) ℝ[X]} {V : Reg}
    (a b c : Fin (r+1)) (tilt : Bool) (hs : s.Allowed V h k)
    (eq : h+k+(h+k)=r) (l : ℝ[X]) (der : derivative s.value = l)
    (M : Square (r+1) ℤ) (A B : Square (r+1) K)
    (heval : ∀ i j, (M i j : ℝ) = (s.column a b c tilt X l j).eval (i.val : ℝ))
    (cast : ∀ i j, (M i j : K) = A i j) (inv : A*B=1) :
    (interior (attainable V 2 r)).Nonempty := by
  have hbody (x) := (hs.body_degree x).trans_eq eq
  have hd (x) := (hs.chart_degree a b c tilt x).trans_eq eq
  have hf := s.first_chart a b c tilt l der hbody
  let U := {x | reach V 2 (s.chart a b c tilt x)}
  have hU : U ∈ 𝓝 0 := hs.chart_reach a b c tilt
  exact interior_of_cover hd (fun _ h => h)
    (hf.certified_cover hd M A B heval cast inv hU)

theorem eval_lift {n : ℕ} (s : Recipe n ℝ[X]) (t : Recipe n ℤ) (a b c : Fin n)
    (tilt : Bool) (l : ℝ[X]) (d : ℤ) (x : ℕ)
    (hs : s.map (evalRingHom (x:ℝ)) = t.map (Int.castRingHom ℝ))
    (hd : l.eval (x:ℝ) = (d : ℝ)) (i : Fin n) :
    (t.column a b c tilt (x:ℤ) d i : ℝ) = (s.column a b c tilt X l i).eval (x:ℝ) := by
  change (Int.castRingHom ℝ) _ = evalRingHom (x:ℝ) _
  rw [column_map,column_map,hs]
  simp [hd]

#print axioms open_of_rank
#print axioms eval_lift
end
end MF25.FullOrbit.Recipe
