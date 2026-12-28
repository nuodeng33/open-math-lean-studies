module
public import StructureCompetition.Physical45.FiveTenBridge
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
noncomputable section
theorem assemble_finite
 (h0 : (Jmod 151 1008 1085).det≠0)
 (h1 : (Jmod 151 1008 1549).det≠0)
 (h2 : (Jmod 151 1008 2022).det≠0)
 (h3 : (Jmod 151 1008 2399).det≠0)
 (h4 : (Jmod 151 1085 1008).det≠0)
 (h5 : (Jmod 151 1085 1549).det≠0)
 (h6 : (Jmod 151 1085 2022).det≠0)
 (h7 : (Jmod 151 1085 2399).det≠0)
 (h8 : (Jmod 151 1549 1008).det≠0)
 (h9 : (Jmod 151 1549 1085).det≠0)
 (h10 : (Jmod 151 1549 2022).det≠0)
 (h11 : (Jmod 151 1549 2399).det≠0)
 (h12 : (Jmod 151 2022 1008).det≠0)
 (h13 : (Jmod 151 2022 1085).det≠0)
 (h14 : (Jmod 151 2022 1549).det≠0)
 (h15 : (Jmod 151 2022 2399).det≠0)
 (h16 : (Jmod 151 2399 1008).det≠0)
 (h17 : (Jmod 151 2399 1085).det≠0)
 (h18 : (Jmod 151 2399 1549).det≠0)
 (h19 : (Jmod 151 2399 2022).det≠0)
 (h20 : (Jmod 473 1008 1085).det≠0)
 (h21 : (Jmod 473 1008 1549).det≠0)
 (h22 : (Jmod 473 1008 2022).det≠0)
 (h23 : (Jmod 473 1008 2399).det≠0)
 (h24 : (Jmod 473 1085 1008).det≠0)
 (h25 : (Jmod 473 1085 1549).det≠0)
 (h26 : (Jmod 473 1085 2022).det≠0)
 (h27 : (Jmod 473 1085 2399).det≠0)
 (h28 : (Jmod 473 1549 1008).det≠0)
 (h29 : (Jmod 473 1549 1085).det≠0)
 (h30 : (Jmod 473 1549 2022).det≠0)
 (h31 : (Jmod 473 1549 2399).det≠0)
 (h32 : (Jmod 473 2022 1008).det≠0)
 (h33 : (Jmod 473 2022 1085).det≠0)
 (h34 : (Jmod 473 2022 1549).det≠0)
 (h35 : (Jmod 473 2022 2399).det≠0)
 (h36 : (Jmod 473 2399 1008).det≠0)
 (h37 : (Jmod 473 2399 1085).det≠0)
 (h38 : (Jmod 473 2399 1549).det≠0)
 (h39 : (Jmod 473 2399 2022).det≠0)
 (h40 : (Jmod 2293 1008 1085).det≠0)
 (h41 : (Jmod 2293 1008 1549).det≠0)
 (h42 : (Jmod 2293 1008 2022).det≠0)
 (h43 : (Jmod 2293 1008 2399).det≠0)
 (h44 : (Jmod 2293 1085 1008).det≠0)
 (h45 : (Jmod 2293 1085 1549).det≠0)
 (h46 : (Jmod 2293 1085 2022).det≠0)
 (h47 : (Jmod 2293 1085 2399).det≠0)
 (h48 : (Jmod 2293 1549 1008).det≠0)
 (h49 : (Jmod 2293 1549 1085).det≠0)
 (h50 : (Jmod 2293 1549 2022).det≠0)
 (h51 : (Jmod 2293 1549 2399).det≠0)
 (h52 : (Jmod 2293 2022 1008).det≠0)
 (h53 : (Jmod 2293 2022 1085).det≠0)
 (h54 : (Jmod 2293 2022 1549).det≠0)
 (h55 : (Jmod 2293 2022 2399).det≠0)
 (h56 : (Jmod 2293 2399 1008).det≠0)
 (h57 : (Jmod 2293 2399 1085).det≠0)
 (h58 : (Jmod 2293 2399 1549).det≠0)
 (h59 : (Jmod 2293 2399 2022).det≠0)
 : FiniteGate := by
 intro a ha b hb c hc n
 simp only [scaleClasses, Finset.mem_insert, Finset.mem_singleton] at ha
 simp only [markClasses, Finset.mem_insert, Finset.mem_singleton] at hb hc
 rcases ha with rfl|rfl|rfl
 · rcases hb with rfl|rfl|rfl|rfl|rfl
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact False.elim (n rfl)
     · exact h0
     · exact h1
     · exact h2
     · exact h3
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h4
     · exact False.elim (n rfl)
     · exact h5
     · exact h6
     · exact h7
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h8
     · exact h9
     · exact False.elim (n rfl)
     · exact h10
     · exact h11
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h12
     · exact h13
     · exact h14
     · exact False.elim (n rfl)
     · exact h15
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h16
     · exact h17
     · exact h18
     · exact h19
     · exact False.elim (n rfl)
 · rcases hb with rfl|rfl|rfl|rfl|rfl
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact False.elim (n rfl)
     · exact h20
     · exact h21
     · exact h22
     · exact h23
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h24
     · exact False.elim (n rfl)
     · exact h25
     · exact h26
     · exact h27
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h28
     · exact h29
     · exact False.elim (n rfl)
     · exact h30
     · exact h31
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h32
     · exact h33
     · exact h34
     · exact False.elim (n rfl)
     · exact h35
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h36
     · exact h37
     · exact h38
     · exact h39
     · exact False.elim (n rfl)
 · rcases hb with rfl|rfl|rfl|rfl|rfl
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact False.elim (n rfl)
     · exact h40
     · exact h41
     · exact h42
     · exact h43
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h44
     · exact False.elim (n rfl)
     · exact h45
     · exact h46
     · exact h47
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h48
     · exact h49
     · exact False.elim (n rfl)
     · exact h50
     · exact h51
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h52
     · exact h53
     · exact h54
     · exact False.elim (n rfl)
     · exact h55
   · rcases hc with rfl|rfl|rfl|rfl|rfl
     · exact h56
     · exact h57
     · exact h58
     · exact h59
     · exact False.elim (n rfl)
#print axioms assemble_finite
end
end StructureCompetition.Physical45.Radial.FiveReduction
