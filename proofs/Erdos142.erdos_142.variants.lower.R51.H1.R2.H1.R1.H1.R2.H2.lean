import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2
import Mathlib

open Filter Real Topology

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1_H1_R2.H2 := by
  intro c ε hc hε m
  have hy : Tendsto (fun x : ℝ => x ^ ε) atTop atTop := tendsto_rpow_atTop hε
  have hlim : Tendsto (fun y : ℝ => y ^ ((m : ℝ) / ε) * exp (-c * y)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((m : ℝ) / ε) c hc
  have hsmall0 := (hlim.comp hy).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [hsmall0, eventually_gt_atTop (0 : ℝ)] with x hs0 hx
  have hs : (x ^ ε) ^ ((m : ℝ) / ε) * exp (-c * x ^ ε) < 1 := by
    simpa using hs0
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hpow : (x ^ ε) ^ ((m : ℝ) / ε) = x ^ m := by
    calc
      (x ^ ε) ^ ((m : ℝ) / ε) = x ^ (ε * ((m : ℝ) / ε)) := by
        rw [← Real.rpow_mul hx.le]
      _ = x ^ (m : ℝ) := by rw [mul_div_cancel₀ _ hε0]
      _ = x ^ m := Real.rpow_natCast x m
  rw [hpow] at hs
  exact le_of_lt (by simpa [mul_comm] using hs)
