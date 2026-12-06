import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1
import Mathlib

open Filter Real
open scoped BigOperators

lemma log_dominance_test (C D : ℝ) (hC : 0 < C) (hD : 0 < D) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ L : ℝ, T ≤ L →
      C * (2 + L ^ ((2 * D)⁻¹)) ^ D < L := by
  let ε : ℝ := (2 * D)⁻¹
  let B : ℝ := C * 3 ^ D + 1
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hB1 : 1 < B := by
    dsimp [B]
    have hpos : 0 < C * 3 ^ D := mul_pos hC (rpow_pos_of_pos (by norm_num) D)
    linarith
  refine ⟨B ^ 2, by positivity, ?_⟩
  intro L hL
  have hT1 : 1 ≤ B ^ 2 := by nlinarith
  have hL1 : 1 ≤ L := hT1.trans hL
  have hLnn : 0 ≤ L := by linarith
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hroot1 : 1 ≤ L ^ ε := Real.one_le_rpow hL1 hε.le
  have hsum : 2 + L ^ ε ≤ 3 * L ^ ε := by nlinarith
  have hlepow : (2 + L ^ ε) ^ D ≤ (3 * L ^ ε) ^ D :=
    Real.rpow_le_rpow (by positivity) hsum hD.le
  have hfactor : (3 * L ^ ε) ^ D = 3 ^ D * (L ^ ε) ^ D :=
    Real.mul_rpow (by norm_num) (rpow_nonneg hLnn ε)
  have hεD : ε * D = 1 / (2 : ℝ) := by
    dsimp [ε]
    field_simp [hD.ne']
  have hiter : (L ^ ε) ^ D = √L := by
    calc
      (L ^ ε) ^ D = L ^ (ε * D) := by rw [← Real.rpow_mul hLnn]
      _ = L ^ (1 / (2 : ℝ)) := by rw [hεD]
      _ = √L := by rw [← Real.sqrt_eq_rpow]
  have hupper : C * (2 + L ^ ε) ^ D ≤ (C * 3 ^ D) * √L := by
    calc
      C * (2 + L ^ ε) ^ D ≤ C * ((3 * L ^ ε) ^ D) :=
        mul_le_mul_of_nonneg_left hlepow hC.le
      _ = (C * 3 ^ D) * √L := by rw [hfactor, hiter]; ring
  have hBsqrt : B ≤ √L := by
    have hs := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_sq hB.le] at hs
  have hspos : 0 < √L := Real.sqrt_pos.mpr (by linarith)
  have hconst : C * 3 ^ D < B := by
    dsimp [B]
    linarith
  have hstrict : (C * 3 ^ D) * √L < L := by
    have h1 : (C * 3 ^ D) * √L < B * √L :=
      mul_lt_mul_of_pos_right hconst hspos
    have h2 : B * √L ≤ √L * √L :=
      mul_le_mul_of_nonneg_right hBsqrt (sqrt_nonneg _)
    have hsq : √L * √L = L := Real.mul_self_sqrt hLnn
    exact h1.trans_le (h2.trans_eq hsq)
  exact lt_of_le_of_lt hupper hstrict

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R2_H1_R1_H1_R1.H2 := by
  intro C D hC hD
  obtain ⟨T, hTnn, hdom⟩ := log_dominance_test C D hC hD
  let ε : ℝ := (2 * D)⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨exp (T ^ ε), 1, ε, exp_pos _, one_pos, hε, ?_⟩
  intro x y hx hy hyx hbound
  let L : ℝ := log x
  let l : ℝ := log (x / y)
  let v : ℝ := (2 + l) ^ D
  let u : ℝ := C * v
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < L := by
    dsimp [L]
    exact Real.log_pos (by linarith)
  have hratio1 : 1 ≤ x / y := one_le_div_iff.mpr (Or.inl ⟨hy, hyx⟩)
  have hl : 0 ≤ l := by
    dsimp [l]
    exact log_nonneg hratio1
  have hcancel : exp (-C * v) * exp u = 1 := by
    rw [← exp_add]
    have hz : -C * v + u = 0 := by dsimp [u]; ring
    rw [hz, exp_zero]
  have hmul0 := mul_le_mul_of_nonneg_right hbound (exp_pos u).le
  have h2 : x ^ 2 ≤ y * exp u := by
    calc
      x ^ 2 = x ^ 2 * (exp (-C * v) * exp u) := by rw [hcancel]; ring
      _ = (x ^ 2 * exp (-C * v)) * exp u := by ring
      _ ≤ y * exp u := hmul0
  have hratiole : x ^ 2 / y ≤ exp u := by
    rw [div_le_iff₀ hy]
    simpa [mul_comm] using h2
  have hratiopos : 0 < x ^ 2 / y := div_pos (pow_pos hxpos 2) hy
  have hlogineq0 : log (x ^ 2 / y) ≤ u := by
    have hlogle := Real.log_le_log hratiopos hratiole
    rwa [log_exp] at hlogle
  have hprod : x ^ 2 / y = x * (x / y) := by
    field_simp [hy.ne']
  have hlogsplit : log (x ^ 2 / y) = L + l := by
    calc
      log (x ^ 2 / y) = log (x * (x / y)) := by rw [hprod]
      _ = L + l := by
        dsimp [L, l]
        exact Real.log_mul hxpos.ne' (div_pos hxpos hy).ne'
  have hLl : L + l ≤ u := by rwa [hlogsplit] at hlogineq0
  have hlbound : L ^ ε - T ^ ε ≤ l := by
    by_cases hLT : L < T
    · have hlpow : L ^ ε < T ^ ε :=
        Real.rpow_lt_rpow hLpos.le hLT hε
      nlinarith
    · have hTle : T ≤ L := le_of_not_gt hLT
      have hstrong : L ^ ε ≤ l := by
        by_contra hnot
        have hllt : l < L ^ ε := lt_of_not_ge hnot
        have hbase : 2 + l < 2 + L ^ ε := by linarith
        have hpowlt : (2 + l) ^ D < (2 + L ^ ε) ^ D :=
          Real.rpow_lt_rpow (by linarith) hbase hD
        have hu_lt : u < C * (2 + L ^ ε) ^ D := by
          dsimp [u, v]
          exact mul_lt_mul_of_pos_left hpowlt hC
        have hdomL := hdom L hTle
        change C * (2 + L ^ ε) ^ D < L at hdomL
        nlinarith
      have hTpow : 0 ≤ T ^ ε := rpow_nonneg hTnn ε
      nlinarith
  have hldef : l = L - log y := by
    dsimp [l, L]
    exact Real.log_div hxpos.ne' hy.ne'
  have hlogy : log y = L - l := by linarith
  let R : ℝ := exp (T ^ ε) * x * exp (-1 * L ^ ε)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hlogR : log R = T ^ ε + L - L ^ ε := by
    dsimp [R, L]
    rw [Real.log_mul (mul_ne_zero (exp_pos _).ne' hxpos.ne') (exp_pos _).ne',
      Real.log_mul (exp_pos _).ne' hxpos.ne', log_exp, log_exp]
    ring
  have hlogfinal : log y ≤ log R := by
    rw [hlogR]
    linarith
  exact (Real.log_le_log_iff hy hRpos).mp hlogfinal
