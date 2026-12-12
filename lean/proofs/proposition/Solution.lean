-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Entropy.ChargeSectorMajorizationRefutation

open scoped BigOperators

-- The counterexample from ChargeSectorMajorizationRefutation.result, evaluated
-- with the spectrum and weight formulas in Target.
private def chargeData : Fin 4 → ℤ := ![0, 0, 1, 1]
private noncomputable def r : Fin 4 → ℝ := ![6/20, 6/20, 7/20, 1/20]
private noncomputable def s : Fin 4 → ℝ := ![7/20, 5/20, 4/20, 4/20]

private noncomputable def fullSpectrum (state : Fin 4 → ℝ) : List ℝ :=
  (List.ofFn state).mergeSort (fun a b => decide (b ≤ a))

private noncomputable def weightAtZero (state : Fin 4 → ℝ) : ℝ :=
  by classical exact ∑ i, if chargeData i = 0 then state i else 0

private noncomputable def sectorAtZero (state : Fin 4 → ℝ) : List ℝ :=
  (((List.finRange 4).filter (fun i => decide (chargeData i = 0))).map
    (fun i => state i / weightAtZero state)).mergeSort (fun a b => decide (b ≤ a))

private lemma r_state : (∀ i, 0 ≤ r i) ∧ (∑ i, r i = 1) := by
  constructor
  · intro i
    rw [r.eq_1]
    fin_cases i <;> norm_num
  · rw [r.eq_1]
    norm_num [Fin.sum_univ_succ]

private lemma s_state : (∀ i, 0 ≤ s i) ∧ (∑ i, s i = 1) := by
  constructor
  · intro i
    rw [s.eq_1]
    fin_cases i <;> norm_num
  · rw [s.eq_1]
    norm_num [Fin.sum_univ_succ]

private lemma full_spectra :
    fullSpectrum r = [7/20, 6/20, 6/20, 1/20] ∧
    fullSpectrum s = [7/20, 5/20, 4/20, 4/20] := by
  constructor
  · change ([6/20, 6/20, 7/20, 1/20] : List ℝ).mergeSort
      (fun a b => decide (b ≤ a)) = _
    apply List.Perm.eq_of_pairwise' (r := fun a b : ℝ => b ≤ a)
      (List.pairwise_mergeSort' _ _) (by norm_num)
    exact (List.mergeSort_perm _ _).trans
      (((List.Perm.swap (7/20 : ℝ) (6/20) [1/20]).cons (6/20)).trans
        (List.Perm.swap (7/20) (6/20) [6/20, 1/20]))
  · change ([7/20, 5/20, 4/20, 4/20] : List ℝ).mergeSort
      (fun a b => decide (b ≤ a)) = _
    exact List.mergeSort_of_pairwise (by norm_num)

private lemma sector_weights : weightAtZero r = 3/5 ∧ weightAtZero s = 3/5 := by
  constructor
  · unfold weightAtZero
    simp_rw [chargeData.eq_1]
    norm_num [r, Fin.sum_univ_succ]
  · unfold weightAtZero
    simp_rw [chargeData.eq_1]
    norm_num [s, Fin.sum_univ_succ]

private lemma sector_spectra :
    sectorAtZero r = [1/2, 1/2] ∧ sectorAtZero s = [7/12, 5/12] := by
  constructor
  · unfold sectorAtZero
    rw [sector_weights.1]
    change ([(6/20 : ℝ) / (3/5), (6/20) / (3/5)].mergeSort
      (fun a b => decide (b ≤ a))) = _
    convert! List.mergeSort_eq_self (fun a b : ℝ => b ≤ a)
      (l := [1/2, 1/2]) (by norm_num) using 1
    norm_num
  · unfold sectorAtZero
    rw [sector_weights.2]
    change ([(7/20 : ℝ) / (3/5), (5/20) / (3/5)].mergeSort
      (fun a b => decide (b ≤ a))) = _
    convert! List.mergeSort_eq_self (fun a b : ℝ => b ≤ a)
      (l := [7/12, 5/12]) (by norm_num) using 1
    norm_num

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have hGlobal :
      (∀ k : ℕ, 1 ≤ k → k ≤ (fullSpectrum r).length →
        ((fullSpectrum s).take k).sum ≤ ((fullSpectrum r).take k).sum) ∧
      (fullSpectrum r).sum = (fullSpectrum s).sum := by
    rw [full_spectra.1, full_spectra.2]
    constructor
    · intro k hk hk4
      norm_num at hk4
      interval_cases k <;> norm_num
    · norm_num
  have hr : 0 < weightAtZero r := by rw [sector_weights.1]; norm_num
  have hs : 0 < weightAtZero s := by rw [sector_weights.2]; norm_num
  have hSector := h 4 chargeData r s r_state.1 r_state.2 s_state.1 s_state.2 hGlobal 0 hr hs
  have hPrefix : ∀ k : ℕ, 1 ≤ k → k ≤ (sectorAtZero r).length →
      ((sectorAtZero s).take k).sum ≤ ((sectorAtZero r).take k).sum := hSector.1
  rw [sector_spectra.1, sector_spectra.2] at hPrefix
  have hFirst := hPrefix 1 (by norm_num) (by norm_num)
  norm_num at hFirst
