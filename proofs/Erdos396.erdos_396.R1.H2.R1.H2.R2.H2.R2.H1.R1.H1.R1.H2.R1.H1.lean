import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R2.H1.R1.H1.R1.H2.R1
-- Credit: @CrimsonSithria
-- H1 := ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro p v j hp hj hcarry
  haveI : Fact p.Prime := ⟨hp⟩
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose]
  let b := max (j + 1) (Nat.log p (2 * v) + 1)
  have hb : Nat.log p (2 * v) < b := by
    dsimp [b]
    omega
  have hk : padicValNat p ((2 * v).choose v) =
      {i ∈ Finset.Ico 1 b | p ^ i ≤ v % p ^ i + ((2 * v) - v) % p ^ i}.card := by
    exact padicValNat_choose (p := p) (n := 2 * v) (k := v) (b := b) (by omega) hb
  have hjmem : j ∈ {i ∈ Finset.Ico 1 b | p ^ i ≤ v % p ^ i + ((2 * v) - v) % p ^ i} := by
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_Ico]
      constructor
      · exact hj
      · dsimp [b]
        omega
    · have hsub : (2 * v) - v = v := by omega
      rw [hsub]
      omega
  have hposcard : 0 < {i ∈ Finset.Ico 1 b | p ^ i ≤ v % p ^ i + ((2 * v) - v) % p ^ i}.card := by
    exact Finset.card_pos.mpr ⟨j, hjmem⟩
  have hposval : 0 < padicValNat p ((2 * v).choose v) := by
    rwa [hk]
  exact ne_of_gt hposval
