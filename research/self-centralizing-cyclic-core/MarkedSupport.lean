import Mathlib

namespace FixedPrimePLength

/-- The vanishing second difference of Boolean coefficients forces the
first difference to vanish in any nontrivial ring of characteristic other than two. -/
theorem indicator_invariant_of_second_difference {ι R : Type*} [Ring R] [Nontrivial R]
    (htwo : (2 : R) ≠ 0) (step : ι → ι) (coeff : ι → R)
    (indicator : ∀ i, coeff i = 0 ∨ coeff i = 1)
    (second : ∀ i, coeff (step (step i)) - 2 * coeff (step i) + coeff i = 0) :
    ∀ i, coeff (step i) = coeff i := by
  intro i
  rcases indicator i with hi | hi <;> rcases indicator (step i) with hj | hj
  · rw [hi, hj]
  · rcases indicator (step (step i)) with hk | hk
    · have impossible := second i
      rw [hi, hj, hk] at impossible
      simp at impossible
      exact (htwo impossible).elim
    · have impossible := second i
      norm_num [hi, hj, hk] at impossible
  · rcases indicator (step (step i)) with hk | hk
    · have impossible := second i
      norm_num [hi, hj, hk] at impossible
    · have impossible := second i
      norm_num [hi, hj, hk] at impossible
      exact (htwo impossible).elim
  · rw [hi, hj]

/-- Applied to the marked tensor words of a cycle, the coefficient equation
says that the permutation preserves that cycle as a subset. -/
theorem marked_set_invariant_of_second_difference {ι R : Type*} [Ring R] [Nontrivial R]
    (htwo : (2 : R) ≠ 0) (step : Equiv.Perm ι) (marked : Set ι) [DecidablePred (· ∈ marked)]
    (second : ∀ i, (if step (step i) ∈ marked then 1 else 0) -
      2 * (if step i ∈ marked then 1 else 0) + (if i ∈ marked then (1 : R) else 0) = 0) :
    ∀ i, step i ∈ marked ↔ i ∈ marked := by
  let coeff : ι → R := fun i => if i ∈ marked then 1 else 0
  have indicator (i : ι) : coeff i = 0 ∨ coeff i = 1 := by
    by_cases hi : i ∈ marked <;> simp [coeff, hi]
  have invariant := indicator_invariant_of_second_difference htwo step coeff indicator second
  intro i
  by_cases hi : i ∈ marked <;> by_cases hstep : step i ∈ marked
  all_goals
    have h := invariant i
    simp [coeff, hi, hstep] at h ⊢

/-- When an original nonzero coefficient and its second translate remain
separated, the second-difference identity forces its first translate to be nonzero. -/
theorem support_invariant_of_second_difference {ι R : Type*} [Ring R]
    (step : ι → ι) (coeff : ι → R)
    (second : ∀ i, coeff (step (step i)) - 2 * coeff (step i) + coeff i = 0)
    (separated : ∀ i, coeff i ≠ 0 → coeff (step i) = 0 → coeff (step (step i)) = 0) :
    ∀ i, coeff i ≠ 0 → coeff (step i) ≠ 0 := by
  intro i hi hstep
  have hnext := separated i hi hstep
  have h := second i
  rw [hstep, hnext] at h
  exact hi (by simpa using h)

end FixedPrimePLength
