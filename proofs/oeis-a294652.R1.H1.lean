import OMAReductions.R_oeis_a294652_R1

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_oeis_a294652_R1.H1 := by
  intro k hlo hhi
  interval_cases k <;> decide +kernel
