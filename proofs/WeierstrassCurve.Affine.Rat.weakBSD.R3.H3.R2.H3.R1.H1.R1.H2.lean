import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1
import Mathlib

/-!
A finite abelian group is torsion over the integers, so its rank is zero.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1.H2 := by
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1.H2
  intro A _ _
  rw [Module.rank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int]
  exact isAddTorsion_of_finite
