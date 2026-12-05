import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R3_H3_R2.H1 := by
  intro k t p hp ht hpk
  exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) (k + 1)) t
