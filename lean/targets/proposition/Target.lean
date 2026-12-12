import Mathlib

open scoped BigOperators

def wishpool_target_prop : Prop :=
  let f (j : ℕ) : ℕ := Nat.fib (j + 1)
  let partitionCount (n : ℕ) : ℕ :=
    Nat.card {s : Finset ℕ // (∀ j ∈ s, 0 < j) ∧ (∑ j ∈ s, f j) = n}
  let isMinimumWithCount (k n : ℕ) : Prop :=
    IsLeast {m : ℕ | 0 < m ∧ partitionCount m = k} n
  let piEqualsRational (n : ℕ) (r : ℚ) : Prop :=
    ∃ (first : ℕ) (halfGaps : List ℕ),
      let indexAndSum := halfGaps.foldl
        (fun (state : ℕ × ℕ) (gap : ℕ) =>
          let nextIndex := state.1 + 2 * gap
          (nextIndex, state.2 + f nextIndex))
        (first, f first)
      let coefficients := ((first - 1) / 2 + 1) :: halfGaps.map (fun gap => gap + 1)
      let value := coefficients.foldr (fun (a : ℕ) (tail : ℚ) => 1 / ((a : ℚ) - tail)) 0
      0 < first ∧ (∀ gap ∈ halfGaps, 0 < gap) ∧ indexAndSum.2 = n ∧ value = r
  let fareySum (a b : ℚ) : ℚ :=
    ((a.num + b.num : ℤ) : ℚ) / ((a.den + b.den : ℕ) : ℚ)
  ∀ i : ℕ, 1 < i →
    let leftCount := f i
    let rightCount := f (i + 2)
    ∃ (leftMinimum rightMinimum lucasMinimum : ℕ) (leftValue rightValue : ℚ),
      isMinimumWithCount leftCount leftMinimum ∧
      isMinimumWithCount rightCount rightMinimum ∧
      isMinimumWithCount (leftCount + rightCount) lucasMinimum ∧
      piEqualsRational leftMinimum leftValue ∧
      piEqualsRational rightMinimum rightValue ∧
      piEqualsRational lucasMinimum (fareySum leftValue rightValue)
