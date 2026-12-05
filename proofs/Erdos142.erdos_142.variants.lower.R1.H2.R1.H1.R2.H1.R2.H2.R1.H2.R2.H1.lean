import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R2.H1 := by
  intro N x hN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < N := zero_lt_one.trans hN1
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  rw [Nat.ceil_le]
  constructor
  · intro h
    calc
      Real.exp (Real.exp x) ≤ Real.exp (Real.exp (Real.log (Real.log (N : ℝ)))) := by
        exact Real.exp_le_exp.mpr (Real.exp_le_exp.mpr h)
      _ = (N : ℝ) := by rw [Real.exp_log hlogN, Real.exp_log hN0]
  · intro h
    have h1 : Real.exp x ≤ Real.log (N : ℝ) := by
      calc
        Real.exp x = Real.log (Real.exp (Real.exp x)) := by rw [Real.log_exp]
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h
    calc
      x = Real.log (Real.exp x) := by rw [Real.log_exp]
      _ ≤ Real.log (Real.log (N : ℝ)) := Real.log_le_log (Real.exp_pos _) h1
