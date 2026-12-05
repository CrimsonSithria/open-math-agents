import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2_H2_R1_H1_R1.H2 := by
  intro q M f
  have hq : 0 < q := by
    have := (f 0).isLt
    omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hfin : (Finset.univ : Finset (Fin q)).Nonempty := ⟨f 0, Finset.mem_univ _⟩
  have hpre : (Finset.univ : Finset (Fin q)).card • ((M : ℝ) / q) ≤
      ∑ x ∈ Icc 1 M, (1 : ℝ) := by
    rw [nsmul_eq_mul]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((Icc 1 M).card : ℝ) = M := by simp
    rw [hcard]
    have huniv : ((Finset.univ : Finset (Fin q)).card : ℝ) = q := by simp
    rw [huniv]
    field_simp
    exact le_rfl
  obtain ⟨c, -, hc⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum
    (s := Icc 1 M) (t := (Finset.univ : Finset (Fin q))) (f := f)
    (w := fun _ => (1 : ℝ)) (b := (M : ℝ) / q)
    (fun x _ => Finset.mem_univ _) hfin hpre
  refine ⟨c, ?_⟩
  have hcr : (M : ℝ) / q ≤ (((Icc 1 M).filter fun n => f n = c).card : ℝ) := by
    simpa using hc
  by_contra hnot
  have hltNat : q * ((Icc 1 M).filter fun n => f n = c).card < M := Nat.lt_of_not_ge hnot
  have hltR : (q : ℝ) * (((Icc 1 M).filter fun n => f n = c).card : ℝ) < M := by
    exact_mod_cast hltNat
  have hltR' : (((Icc 1 M).filter fun n => f n = c).card : ℝ) * q < M := by
    rwa [mul_comm] at hltR
  have hlt : (((Icc 1 M).filter fun n => f n = c).card : ℝ) < M / q := by
    rw [lt_div_iff₀ hqR]
    exact hltR'
  linarith
