import Mathlib

open scoped BigOperators

/-- Majorization of descending spectra, with equality of total mass. -/
private def chargeSectorMajorizes (x y : List ℝ) : Prop :=
  (∀ k : ℕ, 1 ≤ k → k ≤ x.length → (y.take k).sum ≤ (x.take k).sum) ∧ x.sum = y.sum

private noncomputable def chargeSectorFullSpectrum {n : ℕ} (r : Fin n → ℝ) : List ℝ :=
  (List.ofFn r).mergeSort (fun a b => decide (b ≤ a))

private noncomputable def chargeSectorWeight {n : ℕ}
    (charge : Fin n → ℤ) (r : Fin n → ℝ) (q : ℤ) : ℝ :=
  by classical exact ∑ i, if charge i = q then r i else 0

private noncomputable def chargeSectorSpectrum {n : ℕ} (r : Fin n → ℝ)
    (charge : Fin n → ℤ) (q : ℤ) : List ℝ :=
  (((List.finRange n).filter (fun i => decide (charge i = q))).map
    (fun i => r i / chargeSectorWeight charge r q)).mergeSort (fun a b => decide (b ≤ a))

/-- The sectorwise reading of Arias et al., arXiv:2301.02117v1, §7 and Eq. (6.1). -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (charge : Fin n → ℤ) (r s : Fin n → ℝ),
    (∀ i, 0 ≤ r i) → (∑ i, r i = 1) →
    (∀ i, 0 ≤ s i) → (∑ i, s i = 1) →
    chargeSectorMajorizes (chargeSectorFullSpectrum r) (chargeSectorFullSpectrum s) →
    ∀ q : ℤ, 0 < chargeSectorWeight charge r q → 0 < chargeSectorWeight charge s q →
      chargeSectorMajorizes (chargeSectorSpectrum r charge q) (chargeSectorSpectrum s charge q)
