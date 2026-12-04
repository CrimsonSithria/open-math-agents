import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Real Filter
open scoped Topology

theorem test_growth (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop,
      A * ((Nat.ceil ((log (log x)) ^ 2) : ℝ) ^ B) ≤ log x := by
  let q : ℕ := Nat.ceil B
  have hBq : B ≤ (q : ℝ) := Nat.le_ceil B
  have hqpos : 0 < q := Nat.ceil_pos.2 hB
  have hcomp0 :=
    (isLittleO_log_rpow_rpow_atTop (((2 * q : ℕ) : ℝ)) one_pos).comp_tendsto
      tendsto_log_atTop
  have hcomp : (fun x : ℝ => (log (log x)) ^ (((2 * q : ℕ) : ℝ))) =o[atTop]
      (fun x : ℝ => log x) := by
    simpa [Function.comp_def, rpow_one] using hcomp0
  have hcpos : 0 < (A * (2 : ℝ) ^ q)⁻¹ := by positivity
  filter_upwards [hcomp.bound hcpos, eventually_ge_atTop (exp (exp 1))] with x hb hx
  let L : ℝ := log (log x)
  let y : ℝ := L ^ 2
  have hL1 : 1 ≤ L := by
    dsimp [L]
    have hxpos : 0 < x := (exp_pos _).trans_le hx
    have h1 : log (exp (exp 1)) ≤ log x := log_le_log (exp_pos _) hx
    rw [log_exp] at h1
    have h2 : log (exp 1) ≤ log (log x) := log_le_log (exp_pos _) h1
    rw [log_exp] at h2
    exact h2
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hy1 : 1 ≤ y := by
    dsimp [y]
    nlinarith [hL1]
  have hy0 : 0 ≤ y := zero_le_one.trans hy1
  have hmle : (Nat.ceil y : ℝ) ≤ 2 * y := by
    have hlt := Nat.ceil_lt_add_one hy0
    linarith
  have hm1 : (1 : ℝ) ≤ Nat.ceil y := by
    have hp : 0 < Nat.ceil y := Nat.ceil_pos.2 (zero_lt_one.trans_le hy1)
    exact_mod_cast hp
  have hpowBq : ((Nat.ceil y : ℝ) ^ B) ≤ (Nat.ceil y : ℝ) ^ (q : ℝ) :=
    rpow_le_rpow_of_exponent_le hm1 hBq
  rw [rpow_natCast] at hpowBq
  have hpowq : ((Nat.ceil y : ℝ) ^ q) ≤ (2 * y) ^ q :=
    pow_le_pow_left₀ (by positivity) hmle q
  have hyeq : (2 * y) ^ q = (2 : ℝ) ^ q * L ^ (2 * q) := by
    dsimp [y]
    rw [mul_pow]
    congr 1
    rw [← pow_mul, mul_comm]
  have hpowmain : ((Nat.ceil y : ℝ) ^ q) ≤ (2 : ℝ) ^ q * L ^ (2 * q) := hpowq.trans_eq hyeq
  have hnormL : ‖L ^ (((2 * q : ℕ) : ℝ))‖ = L ^ (2 * q) := by
    rw [Real.rpow_natCast]
    exact abs_of_nonneg (pow_nonneg hLpos.le _)
  have hnormlog : ‖log x‖ = log x := by
    refine abs_of_nonneg ?_
    have hxpos : 0 < x := (exp_pos _).trans_le hx
    have h1 : log (exp (exp 1)) ≤ log x := log_le_log (exp_pos _) hx
    rw [log_exp] at h1
    exact (exp_pos 1).le.trans h1
  rw [hnormL, hnormlog] at hb
  have hmain : A * ((Nat.ceil y : ℝ) ^ B) ≤ log x := by
    calc
      A * ((Nat.ceil y : ℝ) ^ B) ≤ A * ((Nat.ceil y : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left hpowBq hA.le
      _ ≤ A * ((2 : ℝ) ^ q * L ^ (2 * q)) :=
        mul_le_mul_of_nonneg_left hpowmain hA.le
      _ = (A * (2 : ℝ) ^ q) * L ^ (2 * q) := by ring
      _ ≤ (A * (2 : ℝ) ^ q) * ((A * (2 : ℝ) ^ q)⁻¹ * log x) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = log x := by
        field_simp
  simpa [L, y] using hmain

theorem inversion_test :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, 3 ≤ x →
      let w := D * exp (-((log (log x)) ^ (2 : ℝ)))
      1 ≤ w ∨ ∃ m : ℕ, 1 ≤ m ∧ exp (A * (m : ℝ) ^ B) ≤ x ∧ exp (-(m : ℝ)) ≤ w := by
  intro A B hA hB
  have hgrow := test_growth A B hA hB
  obtain ⟨X0, hX0⟩ := eventually_atTop.1 hgrow
  let X : ℝ := max X0 3
  let z : ℝ := log (log X)
  refine ⟨exp (z ^ 2), exp_pos _, ?_⟩
  intro x hx
  have hX3 : 3 ≤ X := le_max_right X0 3
  have hXX0 : X0 ≤ X := le_max_left X0 3
  have hexp13 : exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hone_log : ∀ u : ℝ, 3 ≤ u → 1 < log u := by
    intro u hu
    have hu' : exp 1 < u := hexp13.trans_le hu
    have hh := log_lt_log (exp_pos 1) hu'
    rwa [log_exp] at hh
  by_cases hxX : x ≤ X
  · left
    have hxpos : 0 < x := by linarith
    have hlx1 := hone_log x hx
    have hlX1 := hone_log X hX3
    have hlogxX : log x ≤ log X := log_le_log hxpos hxX
    have hll : log (log x) ≤ log (log X) := log_le_log (zero_lt_one.trans hlx1) hlogxX
    have ha0 : 0 ≤ log (log x) := (log_pos hlx1).le
    have hb0 : 0 ≤ log (log X) := (log_pos hlX1).le
    have hsq : (log (log x)) ^ 2 ≤ (log (log X)) ^ 2 := by
      have hprod := mul_nonneg (sub_nonneg.mpr hll) (add_nonneg hb0 ha0)
      nlinarith
    have hexpdec : exp (-((log (log X)) ^ 2)) ≤ exp (-((log (log x)) ^ 2)) :=
      exp_le_exp.mpr (neg_le_neg hsq)
    have hcancel : exp (z ^ 2) * exp (-(z ^ 2)) = 1 := by
      rw [← exp_add]
      simp
    have hmain : 1 ≤ exp (z ^ 2) * exp (-((log (log x)) ^ 2)) := by
      calc
        1 = exp (z ^ 2) * exp (-(z ^ 2)) := hcancel.symm
        _ ≤ exp (z ^ 2) * exp (-((log (log x)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hexpdec (exp_pos _).le
    simpa [z, Real.rpow_two] using hmain
  · right
    have hxXge : X ≤ x := le_of_not_ge hxX
    have hg : A * ((Nat.ceil ((log (log x)) ^ 2) : ℝ) ^ B) ≤ log x :=
      hX0 x (hXX0.trans hxXge)
    let m : ℕ := Nat.ceil ((log (log x)) ^ 2)
    have hx3 : 3 ≤ x := hX3.trans hxXge
    have hxpos : 0 < x := by linarith
    have hl1 := hone_log x hx3
    have hLpos : 0 < log (log x) := log_pos hl1
    have hypos : 0 < (log (log x)) ^ 2 := pow_pos hLpos 2
    have hmpos : 0 < m := Nat.ceil_pos.2 hypos
    refine ⟨m, by omega, ?_, ?_⟩
    · calc
        exp (A * (m : ℝ) ^ B) ≤ exp (log x) := exp_le_exp.mpr hg
        _ = x := exp_log hxpos
    · have hmge : (log (log x)) ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
      have he1 : exp (-(m : ℝ)) ≤ exp (-((log (log x)) ^ 2)) :=
        exp_le_exp.mpr (neg_le_neg hmge)
      have hz0 : 0 ≤ z ^ 2 := sq_nonneg z
      have hD1 : 1 ≤ exp (z ^ 2) := by
        rw [← exp_zero]
        exact exp_le_exp.mpr hz0
      have he2 : exp (-((log (log x)) ^ 2)) ≤
          exp (z ^ 2) * exp (-((log (log x)) ^ 2)) := by
        calc
          exp (-((log (log x)) ^ 2)) = 1 * exp (-((log (log x)) ^ 2)) := (one_mul _).symm
          _ ≤ exp (z ^ 2) * exp (-((log (log x)) ^ 2)) :=
            mul_le_mul_of_nonneg_right hD1 (exp_pos _).le
      have hmain := he1.trans he2
      simpa [z, Real.rpow_two] using hmain

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R1_H1_R1.H2 := by
  exact inversion_test
