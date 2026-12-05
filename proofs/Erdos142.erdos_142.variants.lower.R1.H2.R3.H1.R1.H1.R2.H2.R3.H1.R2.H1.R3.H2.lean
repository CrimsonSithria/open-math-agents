import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3
import Mathlib

private theorem cov4test (S U0 U1 U2 U3 E : Finset ℕ) (f0 f1 f2 f3 : ℕ → ℕ)
    (h : ∀ x ∈ S, (∃ j ∈ U0, f0 j = x) ∨ (∃ j ∈ U1, f1 j = x) ∨ (∃ j ∈ U2, f2 j = x) ∨
      (∃ j ∈ U3, f3 j = x) ∨ x ∈ E) :
    S.card ≤ (U0.filter (fun j => f0 j ∈ S)).card + (U1.filter (fun j => f1 j ∈ S)).card
      + (U2.filter (fun j => f2 j ∈ S)).card + (U3.filter (fun j => f3 j ∈ S)).card + E.card := by
  classical
  obtain ⟨F0, hF0⟩ : ∃ F0, F0 = U0.filter (fun j => f0 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F1, hF1⟩ : ∃ F1, F1 = U1.filter (fun j => f1 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F2, hF2⟩ : ∃ F2, F2 = U2.filter (fun j => f2 j ∈ S) := ⟨_, rfl⟩
  obtain ⟨F3, hF3⟩ : ∃ F3, F3 = U3.filter (fun j => f3 j ∈ S) := ⟨_, rfl⟩
  rw [← hF0, ← hF1, ← hF2, ← hF3]
  have hsub : S ⊆ F0.image f0 ∪ F1.image f1 ∪ F2.image f2 ∪ F3.image f3 ∪ E := by
    intro x hx
    rcases h x hx with ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩ | hE
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩))))
      rw [hF0]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩))))
      rw [hF1]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩)))
      rw [hF2]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · refine Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨j, ?_, e⟩))
      rw [hF3]
      exact Finset.mem_filter.mpr ⟨hj, by rw [e]; exact hx⟩
    · exact Finset.mem_union_right _ hE
  have a0 : (F0.image f0).card ≤ F0.card := Finset.card_image_le
  have a1 : (F1.image f1).card ≤ F1.card := Finset.card_image_le
  have a2 : (F2.image f2).card ≤ F2.card := Finset.card_image_le
  have a3 : (F3.image f3).card ≤ F3.card := Finset.card_image_le
  have b1 := Finset.card_le_card hsub
  have b2 := Finset.card_union_le (F0.image f0 ∪ F1.image f1 ∪ F2.image f2 ∪ F3.image f3) E
  have b3 := Finset.card_union_le (F0.image f0 ∪ F1.image f1 ∪ F2.image f2) (F3.image f3)
  have b4 := Finset.card_union_le (F0.image f0 ∪ F1.image f1) (F2.image f2)
  have b5 := Finset.card_union_le (F0.image f0) (F1.image f1)
  omega

namespace ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3_H2

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := by
  intro N A hN hA
  constructor
  · intro t ht
    interval_cases t <;> omega
  · have hcov := cov4test A (Finset.range (N / 4)) (Finset.range (N / 4)) (Finset.range (N / 4))
      (Finset.range (N / 4)) (Finset.Ico (N - 3) N)
      (fun i => 0 * (N / 4) + i * 1) (fun i => 1 * (N / 4) + i * 1)
      (fun i => 2 * (N / 4) + i * 1) (fun i => 3 * (N / 4) + i * 1) ?_
    · have hE : (Finset.Ico (N - 3) N).card = 3 := by rw [Nat.card_Ico]; omega
      have hsum : (∑ t ∈ Finset.range 4, ((Finset.range (N / 4)).filter (fun i => t * (N / 4) + i * 1 ∈ A)).card)
          = ((Finset.range (N / 4)).filter (fun i => 0 * (N / 4) + i * 1 ∈ A)).card +
            ((Finset.range (N / 4)).filter (fun i => 1 * (N / 4) + i * 1 ∈ A)).card +
            ((Finset.range (N / 4)).filter (fun i => 2 * (N / 4) + i * 1 ∈ A)).card +
            ((Finset.range (N / 4)).filter (fun i => 3 * (N / 4) + i * 1 ∈ A)).card := by
        simp [Finset.sum_range_succ]
      omega
    · intro x hx
      have hxN : x < N := Finset.mem_range.mp (hA hx)
      by_cases c0 : x < N / 4
      · left
        exact ⟨x, Finset.mem_range.mpr c0, by omega⟩
      by_cases c1 : x < 2 * (N / 4)
      · right; left
        exact ⟨x - N / 4, Finset.mem_range.mpr (by omega), by omega⟩
      by_cases c2 : x < 3 * (N / 4)
      · right; right; left
        exact ⟨x - 2 * (N / 4), Finset.mem_range.mpr (by omega), by omega⟩
      by_cases c3 : x < 4 * (N / 4)
      · right; right; right; left
        exact ⟨x - 3 * (N / 4), Finset.mem_range.mpr (by omega), by omega⟩
      · right; right; right; right
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

end ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3.H2 := ODStep_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H1_R3_H2.leaf
