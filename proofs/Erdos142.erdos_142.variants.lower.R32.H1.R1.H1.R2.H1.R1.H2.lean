import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1
import Mathlib

namespace CycTest

open Finset

lemma apFree_iff_nat {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

end CycTest

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R2_H1_R1.H2 := by
  classical
  intro N k hN hk A hA
  haveI : NeZero (3 * N) := ⟨by omega⟩
  let B : Finset (ZMod (3 * N)) := A.image fun x : ℕ => (x : ZMod (3 * N))
  have hxlt : ∀ x ∈ A, x < 3 * N := by
    intro x hx
    have hxN := (Finset.mem_Icc.mp (hA hx)).2
    omega
  have hinjcast : Set.InjOn (fun x : ℕ => (x : ZMod (3 * N))) (A : Set ℕ) := by
    intro x hx y hy hxy
    have hval := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt (hxlt x hx), ZMod.val_natCast_of_lt (hxlt y hy)] at hval
  refine ⟨B, Finset.card_image_of_injOn hinjcast, ?_⟩
  intro a d hinj hmem hfree
  have hmem_nat : ∀ i < k, ∃ x ∈ A, (x : ZMod (3 * N)) = a + (i : ZMod (3 * N)) * d := by
    intro i hi
    exact Finset.mem_image.mp (hmem ⟨i, hi⟩)
  choose xs hxsA hxseq using hmem_nat
  have hxs_le : ∀ i (hi : i < k), xs i hi ≤ N := fun i hi =>
    (Finset.mem_Icc.mp (hA (hxsA i hi))).2
  have hstep : ∀ i (hi : i + 1 < k),
      xs (i + 1) hi + xs 0 (by omega) = xs i (by omega) + xs 1 (by omega) := by
    intro i hi
    have hEqZ : ((xs (i + 1) hi + xs 0 (by omega) : ℕ) : ZMod (3 * N)) =
        ((xs i (by omega) + xs 1 (by omega) : ℕ) : ZMod (3 * N)) := by
      push_cast
      rw [hxseq (i + 1) hi, hxseq 0 (by omega), hxseq i (by omega), hxseq 1 (by omega)]
      push_cast
      ring
    have hval := congrArg ZMod.val hEqZ
    have hlt1 : xs (i + 1) hi + xs 0 (by omega) < 3 * N := by
      have h1 := hxs_le (i + 1) hi; have h0 := hxs_le 0 (by omega); omega
    have hlt2 : xs i (by omega) + xs 1 (by omega) < 3 * N := by
      have h1 := hxs_le i (by omega); have h2 := hxs_le 1 (by omega); omega
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have hne01 : xs 0 (by omega) ≠ xs 1 (by omega) := by
    intro heq
    have h0 := hxseq 0 (by omega)
    have h1 := hxseq 1 (by omega)
    rw [heq] at h0
    have hv : (fun i : Fin k ↦ a + (i.val : ZMod (3 * N)) * d) ⟨0, by omega⟩ =
        (fun i : Fin k ↦ a + (i.val : ZMod (3 * N)) * d) ⟨1, by omega⟩ := by
      simpa using h0.symm.trans h1
    have hfi := hinj hv
    have hval01 : (0 : ℕ) = 1 := congrArg Fin.val hfi
    omega
  have hno := (CycTest.apFree_iff_nat (A := (A : Set ℕ)) (by omega : 1 < k)).mp hfree
  apply hno
  rcases lt_or_gt_of_ne hne01 with hlt | hgt
  · let δ : ℕ := xs 1 (by omega) - xs 0 (by omega)
    have hδ : 0 < δ := by omega
    have hind : ∀ i (hi : i < k), xs i hi = xs 0 (by omega) + i * δ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have hp' := ih (by omega)
        have hs := hstep i hi
        have : xs (i + 1) hi = xs i (by omega) + δ := by omega
        rw [this, hp']; ring
    refine ⟨xs 0 (by omega), δ, hδ, fun i hi => ?_⟩
    rw [← hind i hi]
    exact hxsA i hi
  · let δ : ℕ := xs 0 (by omega) - xs 1 (by omega)
    have hδ : 0 < δ := by omega
    have hstep_dec : ∀ i (hi : i + 1 < k), xs i (by omega) = xs (i + 1) hi + δ := by
      intro i hi
      have hs := hstep i hi
      omega
    have hrev : ∀ j (hj : j < k), xs (k - 1 - j) (by omega) = xs (k - 1) (by omega) + j * δ := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hp' := ih (by omega)
        have hidx : k - 1 - (j + 1) + 1 = k - 1 - j := by omega
        have hs := hstep_dec (k - 1 - (j + 1)) (by omega)
        have hcongr : xs (k - 1 - (j + 1) + 1) (by omega) = xs (k - 1 - j) (by omega) := by
          congr 1
        rw [hcongr] at hs
        rw [hs, hp']; ring
    refine ⟨xs (k - 1) (by omega), δ, hδ, fun j hj => ?_⟩
    rw [← hrev j hj]
    exact hxsA (k - 1 - j) (by omega)
