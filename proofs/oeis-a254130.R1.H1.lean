import OMAReductions.R_oeis_a254130_R1

-- Step oeis-a254130.R1.H1
-- Credit: @CrimsonSithria

theorem OMA.solution : OMA.R_oeis_a254130_R1.H1 := by
  unfold OMA.R_oeis_a254130_R1.H1 OMA.S_oeis_a254130.ExclusionaryFactorial
  intro d hd
  -- Kernel-friendly digit computation via the ofDigits round-trip.
  have hdig16 : Nat.digits 10 16 = [6, 1] := by
    have hval : Nat.ofDigits 10 [6, 1] = 16 := by decide
    rw [← hval]
    apply Nat.digits_ofDigits 10 (by decide) _
      (fun l hl => by fin_cases hl <;> decide)
      (fun h => by simp)
  have hfact : Nat.factorial 16 = 20922789888000 := by decide
  have hdigf : Nat.digits 10 20922789888000 =
      [0, 0, 0, 8, 8, 8, 9, 8, 7, 2, 2, 9, 0, 2] := by
    have hval : Nat.ofDigits 10 [0, 0, 0, 8, 8, 8, 9, 8, 7, 2, 2, 9, 0, 2] =
        20922789888000 := by decide
    rw [← hval]
    apply Nat.digits_ofDigits 10 (by decide) _
      (fun l hl => by fin_cases hl <;> decide)
      (fun h => by simp)
  rw [hdig16] at hd
  rw [hfact, hdigf]
  fin_cases hd <;> decide
