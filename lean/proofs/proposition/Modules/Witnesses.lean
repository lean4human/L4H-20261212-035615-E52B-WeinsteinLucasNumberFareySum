import LucasMinimum
import Mediant

namespace LucasFarey

def startIndex (i : ℕ) := if i%2=0 then 3 else 5

def halfGaps (i : ℕ) : List ℕ := List.replicate ((i-2)/2) 2

def step (state : ℕ×ℕ) (gap : ℕ) : ℕ×ℕ :=
  let next := state.1+2*gap
  (next,state.2+f next)

def stateOf (i : ℕ) : ℕ×ℕ := (halfGaps i).foldl step (startIndex i,f (startIndex i))

def coeffs (i : ℕ) := ((startIndex i-1)/2+1) :: (halfGaps i).map (fun gap => gap+1)

theorem start_pos (i : ℕ) : 0<startIndex i := by unfold startIndex; split <;> omega

theorem halfGaps_pos (i : ℕ) : ∀ gap ∈ halfGaps i, 0<gap := by
  intro gap h
  have he := List.eq_of_mem_replicate (show gap ∈ List.replicate ((i-2)/2) 2 from h)
  omega

theorem start_step (i : ℕ) : startIndex (i+2)=startIndex i := by
  unfold startIndex
  rw [show (i+2)%2=i%2 by omega]

theorem gaps_step (i : ℕ) (hi : 2≤ i) : halfGaps (i+2) = halfGaps i ++ [2] := by
  unfold halfGaps
  rw [show (i+2-2)/2=(i-2)/2+1 by omega,List.replicate_add]
  rfl

theorem coeffs_step (i : ℕ) (hi : 2≤ i) : coeffs (i+2)=coeffs i++[3] := by
  simp [coeffs,start_step,gaps_step i hi]

theorem coeffs_bounds (i : ℕ) : ∀ a ∈ coeffs i, 2≤ a := by
  intro a ha
  simp only [coeffs,List.mem_cons,List.mem_map] at ha
  rcases ha with rfl | ⟨g,hg,rfl⟩
  · unfold startIndex
    split <;> decide
  · have := halfGaps_pos i g hg
    omega

theorem state_step (i : ℕ) (hi : 2≤ i) : stateOf (i+2) = step (stateOf i) 2 := by
  simp [stateOf,start_step,gaps_step i hi,List.foldl_append]

theorem state_exact (i : ℕ) (hi : 2≤ i) : stateOf i=(2*i-1,P i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hs : i≤3
    · interval_cases i <;> decide
    · have h := ih (i-2) (by omega) (by omega)
      have hstate := state_step (i-2) (by omega)
      rw [show i-2+2=i by omega,h] at hstate
      rw [hstate,P_rec i hi]
      simp only [step]
      have he : 2*(i-2)-1+2*2=2*i-1 := by omega
      rw [he,Nat.add_comm]

theorem Q_pos (i : ℕ) : 0<Q i := by unfold Q; have := f_positive (2*i+5); omega

theorem P_pos (i : ℕ) (hi : 2≤ i) : 0<P i :=
  (f_positive _).trans_le (P_interval i hi).1

end LucasFarey
