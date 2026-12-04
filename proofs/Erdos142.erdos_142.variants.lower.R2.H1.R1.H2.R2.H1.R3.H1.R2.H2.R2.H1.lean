import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2
import Mathlib

open Finset

/-- A set with no four-term arithmetic progression has no four points in progression. -/
lemma no_ap4_of_free {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 4)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D)
    (h3 : u + 3 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
  have hk : (1 : ℕ∞) < (4 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

/-- Each forbidden overlap pattern already contains a four-term arithmetic progression. -/
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R2.H1 := by
  classical
  intro A hfree d s hds
  rw [Finset.card_filter_eq_zero_iff]
  intro x hxA hxp
  rcases hxp with ⟨hxs, hx2s, hxd, hxds, hxd2s⟩
  simp at hds
  rcases hds with h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 1) hfree (by decide : 0 < 1)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxds)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 2) hfree (by decide : 0 < 2)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxd2s)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 2) hfree (by decide : 0 < 2)
      hxA
      (by simpa using hxd)
      (by simpa using hxs)
      (by simpa using hxds)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 1) hfree (by decide : 0 < 1)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxd)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := (x + 2)) (t := 1) hfree (by decide : 0 < 1)
      (by simpa using hxs)
      (by simpa using hxd)
      (by simpa using hx2s)
      (by simpa using hxds)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 3) hfree (by decide : 0 < 3)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxd2s)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 2) hfree (by decide : 0 < 2)
      hxA
      (by simpa using hx2s)
      (by simpa using hxd)
      (by simpa using hxd2s)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 2) hfree (by decide : 0 < 2)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxds)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 4) hfree (by decide : 0 < 4)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxd2s)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 2) hfree (by decide : 0 < 2)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxd)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := x) (t := 3) hfree (by decide : 0 < 3)
      hxA
      (by simpa using hxs)
      (by simpa using hx2s)
      (by simpa using hxds)
  · rcases h with ⟨rfl, rfl⟩
    exact no_ap4_of_free (u := (x + 4)) (t := 2) hfree (by decide : 0 < 2)
      (by simpa using hxs)
      (by simpa using hxd)
      (by simpa using hx2s)
      (by simpa using hxds)
