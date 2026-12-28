module

public import Ch4.Uniform
public import Ch4.Sharp
public import PairLaurent.Main
public import Ch4.Maximum

@[expose] public section
set_option maxRecDepth 48000
set_option maxHeartbeats 4800000


#print axioms MultiplicationBudget.PairLaurent.joint_B
#print axioms MultiplicationBudget.PairLaurent.joint_C
#print axioms MultiplicationBudget.PairC.criterion_iff
#print axioms MultiplicationBudget.PairC.positive_iff
#print axioms MultiplicationBudget.PairCReal.joint_iff
#print axioms MultiplicationBudget.RegularB.eta_zero
#print axioms MultiplicationBudget.RegularB.sharp_compact
#print axioms MultiplicationBudget.BUniform.published_uniform_error
#print axioms MultiplicationBudget.JointDensity.weights_closure
#print axioms MultiplicationBudget.JointDensity.exact_closure
#print axioms MultiplicationBudget.JointDensity.single_target_minimum
#print axioms MultiplicationBudget.JointDensity.worst_attained_three
#print axioms MultiplicationBudget.JointDensity.exact_shell_dense
#print axioms MultiplicationBudget.JointDensity.shell_supremum
#print axioms MultiplicationBudget.JointDensity.dSix_iff_zero
