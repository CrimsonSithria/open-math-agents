import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1
import Mathlib

/-- A largest fiber of a finite coloring has at least the average size. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R2_H1_R1.H2 := by
  intro S q hq c
  by_contra hcon
  push_neg at hcon
  have hcard : S.card = ∑ j : Fin q, (S.filter fun x => c x = j).card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ _)
  have hlt : ∑ j : Fin q, q * (S.filter fun x => c x = j).card
      < ∑ _j : Fin q, S.card :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hq⟩⟩) (fun j _ => hcon j)
  rw [← Finset.mul_sum, ← hcard, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt
