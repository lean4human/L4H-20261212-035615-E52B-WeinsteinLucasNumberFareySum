import Target
import Witnesses

open LucasFarey

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro i hi
  let a := continuedValue (coeffs i) 0
  let b := continuedValue (coeffs (i+2)) 0
  refine ⟨P i,P (i+2),Q i,a,b,?_,?_,?_,?_,?_,?_⟩
  · have h := square_minimum i hi
    refine ⟨⟨P_pos i hi,h.1⟩,?_⟩
    intro n hn
    by_contra hlt
    have hcount := h.2.2 n (by omega)
    exact (Nat.ne_of_lt hcount) hn.2
  · have h := square_minimum (i+2) (by omega)
    refine ⟨⟨P_pos (i+2) (by omega),h.1⟩,?_⟩
    intro n hn
    by_contra hlt
    have hcount := h.2.2 n (by omega)
    exact (Nat.ne_of_lt hcount) hn.2
  · have h := lucas_minimum i hi
    refine ⟨⟨Q_pos i,h.1⟩,?_⟩
    intro n hn
    by_contra hlt
    have hcount := h.2 n (by omega)
    exact (Nat.ne_of_lt hcount) hn.2
  · refine ⟨startIndex i,halfGaps i,start_pos i,halfGaps_pos i,?_,rfl⟩
    change (stateOf i).2=P i
    rw [state_exact i hi]
  · refine ⟨startIndex (i+2),halfGaps (i+2),start_pos _,halfGaps_pos _,?_,rfl⟩
    change (stateOf (i+2)).2=P (i+2)
    rw [state_exact (i+2) (by omega)]
  · refine ⟨startIndex i,halfGaps i++[3],start_pos i,?_,?_,?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact halfGaps_pos i g h
      · have he := List.mem_singleton.mp h
        omega
    · change (((halfGaps i++[3]).foldl step (startIndex i,f (startIndex i))).2)=Q i
      rw [List.foldl_append]
      change (step (stateOf i) 3).2=Q i
      rw [state_exact i hi]
      simp only [step,Q]
      rw [show 2*i-1+2*3=2*i+5 by omega,Nat.add_comm]
    · change continuedValue (((startIndex i-1)/2+1)::(halfGaps i++[3]).map (fun gap => gap+1)) 0 =
        fareySum a b
      rw [List.map_append]
      change continuedValue (coeffs i++[4]) 0 = fareySum a b
      dsimp [a,b]
      rw [coeffs_step i hi]
      exact continued_mediant (coeffs i) (coeffs_bounds i)
