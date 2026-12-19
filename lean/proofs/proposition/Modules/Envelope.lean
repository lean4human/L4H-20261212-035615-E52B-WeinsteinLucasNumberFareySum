import GapRecurrence

namespace LucasFarey

def U (j : ℕ) : ℕ :=
  if j=0 ∨ j=2 then 1 else if j%2=0 then 2*f (j/2-1) else f ((j+1)/2)

theorem U_odd (s : ℕ) : U (2*s+1) = f (s+1) := by
  unfold U
  rw [ite_eq_right (by omega : ¬ (2*s+1=0 ∨ 2*s+1=2)),
    ite_eq_right (by omega : ¬ (2*s+1)%2=0),show (2*s+1+1)/2=s+1 by omega]

theorem U_even (s : ℕ) (hs : 2≤ s) : U (2*s) = 2*f (s-1) := by
  unfold U
  rw [ite_eq_right (by omega : ¬ (2*s=0 ∨ 2*s=2)),
    ite_eq_left (by omega : (2*s)%2=0), show (2*s)/2=s by omega]

theorem U_succ (j : ℕ) : U j ≤ U (j+1) := by
  by_cases hsmall : j≤2
  · interval_cases j <;> decide
  · let s := j/2
    have hs : 1≤ s := by dsimp [s]; omega
    by_cases he : j%2=0
    · have h : j=2*s := by dsimp [s]; omega
      rw [h,U_even s (by omega),U_odd]
      have hrec := f_rec (s-1)
      rw [show s-1+2=s+1 by omega,show s-1+1=s by omega] at hrec
      have hm := f_monotone (show s-1≤ s by omega)
      omega
    · have h : j=2*s+1 := by dsimp [s]; omega
      rw [h,U_odd,show 2*s+1+1=2*(s+1) by omega,U_even (s+1) (by omega),
        show s+1-1=s by omega]
      exact f_succ_le_double s

theorem U_mono : Monotone U := monotone_nat_of_le_succ U_succ

theorem U_positive (j : ℕ) : 0<U j :=
  (show 0<U 0 by decide).trans_le (U_mono (Nat.zero_le j))

theorem U_rec (j : ℕ) (hj : 7≤j) :
    U j = U (j-2)+U (j-4) := by
  let s := j/2
  have hs : 3≤ s := by dsimp [s]; omega
  by_cases he : j%2=0
  · have h : j=2*s := by dsimp [s]; omega
    have hs' : 4≤ s := by omega
    rw [h,U_even s (by omega),show 2*s-2=2*(s-1) by omega,
      show 2*s-4=2*(s-2) by omega,U_even _ (by omega),U_even _ (by omega)]
    have hr := f_rec (s-3)
    rw [show s-1-1=s-2 by omega,show s-2-1=s-3 by omega]
    rw [show s-3+2=s-1 by omega,show s-3+1=s-2 by omega] at hr
    omega
  · have h : j=2*s+1 := by dsimp [s]; omega
    rw [h,U_odd,show 2*s+1-2=2*(s-1)+1 by omega,
      show 2*s+1-4=2*(s-2)+1 by omega,U_odd,U_odd]
    have hr := f_rec (s-1)
    rw [show s-1+2=s+1 by omega,show s-1+1=s by omega] at hr
    rw [show s-1+1=s by omega,show s-2+1=s-1 by omega]
    omega

theorem U_gap_three (j : ℕ) (hj : 7≤j) : 2*U (j-3) ≤ U j := by
  let s := j/2
  have hs : 3≤ s := by dsimp [s]; omega
  by_cases he : j%2=0
  · have h : j=2*s := by dsimp [s]; omega
    rw [h,U_even s (by omega),show 2*s-3=2*(s-2)+1 by omega,U_odd,
      show s-2+1=s-1 by omega]
  · have h : j=2*s+1 := by dsimp [s]; omega
    rw [h,U_odd, show 2*s+1-3=2*(s-1) by omega,U_even _ (by omega),
      show s-1-1=s-2 by omega]
    have hr₁ := f_rec (s-2)
    have hr₂ := f_rec (s-1)
    have hratio := f_ratio (n:=s-2) (by omega)
    rw [show s-2+2=s by omega,show s-2+1=s-1 by omega] at hr₁
    rw [show s-1+2=s+1 by omega,show s-1+1=s by omega] at hr₂
    rw [show s-2+1=s-1 by omega] at hratio
    omega

theorem H_le_previous {j n : ℕ} (hj : 2≤j) (hn : f j≤n)
    (bound : ∀ m < f (j-1), F m ≤ U (j-2)) :
    H j n ≤ U (j-2) := by
  unfold H
  by_cases h : n≤f (j+1)-2
  · have href := B_reflect (j-1) n (by rwa [show j-1+2=j+1 by omega])
    rw [show j-1+2=j+1 by omega] at href
    have hr := f_rec (j-1)
    rw [show j-1+2=j+1 by omega,show j-1+1=j by omega] at hr
    rw [href, ← F_eq_B (by
      rw [show j-1+1=j by omega]
      have hm := f_monotone (show j-1≤j by omega)
      have hp := f_positive j
      omega)]
    exact bound _ (by have hp := f_positive (j-1); omega)
  · rw [B_zero (by rw [show j-1+2=j+1 by omega]; omega)]
    omega

theorem F_upper (j n : ℕ) (hn : n < f (j+1)) : F n ≤ U j := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j ih =>
    by_cases hj : j≤6
    · interval_cases j <;>
        have hh : F n = B _ n := F_eq_B hn <;>
        rw [hh] <;>
        (first | change n < 1 at hn | change n < 2 at hn | change n < 3 at hn |
          change n < 5 at hn | change n < 8 at hn | change n < 13 at hn | change n < 21 at hn) <;>
        interval_cases n <;> decide
    · have hj' : 7≤j := by omega
      by_cases he : n < f j
      · exact (ih (j-1) (by omega) n (by rwa [show j-1+1=j by omega])).trans
          (U_mono (by omega))
      · let x := n-f j
        have hx : n=f j+x := by dsimp [x]; omega
        have hr := f_rec (j-1)
        rw [show j-1+2=j+1 by omega,show j-1+1=j by omega] at hr
        have hu : x < f (j-1) := by omega
        rw [hx,F_split (j:=j) (by omega) hu]
        by_cases hsmall : x < f (j-3)
        · rw [H_gap_rec (j:=j) (by omega) hsmall,U_rec j hj']
          rw [Nat.add_comm (U (j-2))]
          apply Nat.add_le_add
          · exact ih (j-4) (by omega) x (by rwa [show j-4+1=j-3 by omega])
          · apply ih (j-2) (by omega)
            rw [show j-2+1=j-1 by omega]
            have hr := f_rec (j-3)
            rw [show j-3+2=j-1 by omega,show j-3+1=j-2 by omega] at hr
            omega
        · by_cases hmid : x < f (j-2)
          · have hg := H_gap_three (k:=j-3) (by omega) (by omega : f (j-3)≤x)
                (by rwa [show j-3+1=j-2 by omega])
            rw [show j-3+3=j by omega] at hg
            rw [hg]
            have hb := ih (j-3) (by omega) x (by rwa [show j-3+1=j-2 by omega])
            have hu' := U_gap_three j hj'
            omega
          · have hg := H_gap_two (k:=j-2) (by omega) (by omega : f (j-2)≤x)
            rw [show j-2+2=j by omega] at hg
            rw [hg,U_rec j hj']
            have hFx := ih (j-2) (by omega) x (by rwa [show j-2+1=j-1 by omega])
            have hH := H_le_previous (j:=j-2) (by omega) (by omega : f (j-2)≤x)
              (fun m hm => ih (j-4) (by omega) m (by
                rw [show j-4+1=j-2-1 by omega]
                exact hm))
            rw [show j-2-2=j-4 by omega] at hH
            omega


end LucasFarey
