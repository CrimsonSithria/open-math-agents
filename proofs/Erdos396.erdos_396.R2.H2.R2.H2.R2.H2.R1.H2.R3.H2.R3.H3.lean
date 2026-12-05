import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 := by
  intro p m r hp hd
  rw [Nat.mod_pow_succ, pow_succ]
  nlinarith [Nat.zero_le (m % p ^ r), Nat.zero_le (p ^ r)]
