import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R3.H1.R2.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1
-- Credit: @CrimsonSithira
-- T, the shift of T by s, and the shift of T by 2s lie in B and are pairwise
-- disjoint. Translation is injective, so B has at least three copies of T.

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro T B s _ hB hT
  let f1 : ℕ → ℕ := fun x => x + s
  let f2 : ℕ → ℕ := fun x => x + 2 * s
  have hinj1 : Function.Injective f1 := fun _ _ h => Nat.add_right_cancel h
  have hinj2 : Function.Injective f2 := fun _ _ h => Nat.add_right_cancel h
  have hcard1 : (T.image f1).card = T.card := Finset.card_image_of_injective T hinj1
  have hcard2 : (T.image f2).card = T.card := Finset.card_image_of_injective T hinj2
  have hsubT : T ⊆ B := fun x hx => (hB x hx).1
  have hsub1 : T.image f1 ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hB x hx).2.1
  have hsub2 : T.image f2 ⊆ B := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hB x hx).2.2
  have hd01 : Disjoint T (T.image f1) := by
    rw [Finset.disjoint_left]
    intro a ha haim
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haim
    exact (hT y hy).1 ha
  have hd02 : Disjoint T (T.image f2) := by
    rw [Finset.disjoint_left]
    intro a ha haim
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haim
    exact (hT y hy).2 ha
  have hd12 : Disjoint (T.image f1) (T.image f2) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z, hz, hzq⟩ := Finset.mem_image.mp hb
    have hys : y + s = z + 2 * s := by simpa [f1, f2] using hzq.symm
    have hyz : y = z + s := Nat.add_right_cancel <| by
      calc
        y + s = z + 2 * s := hys
        _ = z + (s + s) := by rw [Nat.two_mul]
        _ = z + s + s := by rw [Nat.add_assoc]
    exact (hT z hz).1 (hyz ▸ hy)
  have hdU : Disjoint (T ∪ T.image f1) (T.image f2) :=
    Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hsub : T ∪ T.image f1 ∪ T.image f2 ⊆ B := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact hsubT ha
      · exact hsub1 ha
    · exact hsub2 ha
  have heq : (T ∪ T.image f1 ∪ T.image f2).card = 3 * T.card := by
    rw [Finset.card_union_of_disjoint hdU, Finset.card_union_of_disjoint hd01, hcard1, hcard2]
    omega
  exact heq.symm.trans_le (Finset.card_le_card hsub)
