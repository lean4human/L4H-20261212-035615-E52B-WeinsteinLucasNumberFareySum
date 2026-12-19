import FirstMinimum

namespace LucasFarey

def L (i : ℕ) := f i + f (i+2)

def Q (i : ℕ) := f (2*i+5) + P i

theorem before_square_range {i x : ℕ} (hi : 2≤ i) (hx : x < f (2*i-1)) :
    F x < f i := by
  by_cases hs : i=2
  · subst i
    have h := F_upper 2 x hx
    exact h.trans_lt (by decide)
  · have h := F_upper (2*i-2) x (by rwa [show 2*i-2+1=2*i-1 by omega])
    rw [show 2*i-2=2*(i-1) by omega,U_even _ (by omega),show i-1-1=i-2 by omega] at h
    have hr := f_rec (i-2)
    rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at hr
    have hs' := f_strict (show 1≤ i-2 by omega) (show i-2< i-1 by omega)
    omega

theorem lucas_minimum (i : ℕ) (hi : 2≤ i) : F (Q i) = L i ∧ ∀ n<Q i, F n<L i := by
  have hP := P_interval i hi
  have hsquare := square_minimum i hi
  let M := 2*i+5
  let j := 2*i-1
  have hj : 1≤ j := by dsimp [j]; omega
  have hjM : j+6=M := by dsimp [j,M]; omega
  have hji : j+1=2*i := by dsimp [j]; omega
  have hg := F_gap_even j 3 (P i) hj (by decide) hP.1 (by rw [hji]; exact hP.2)
  rw [show j+2*3=M by omega] at hg
  have hres : F (Q i)=L i := by
    change F (f M+P i) = L i
    rw [hg.1,hsquare.1,hsquare.2.1, L, lucas_expand i (by omega)]
  refine ⟨hres,?_⟩
  intro n hn
  by_cases hsmall : n<f M
  · have hb := F_upper (M-1) n (by rw [show M-1+1=M by omega]; exact hsmall)
    rw [show M-1=2*(i+2) by dsimp [M]; omega,U_even _ (by omega),
      show i+2-1=i+1 by omega] at hb
    exact hb.trans_lt (earlier_even_lt_lucas i hi)
  · let x := n-f M
    have hnx : n=f M+x := by dsimp [x]; omega
    have hx : x<P i := by change n<f M+P i at hn; omega
    by_cases hxprev : x<f j
    · have hmon : f (2*i)≤ f (M-3) := f_monotone (by dsimp [M]; omega)
      have hF := before_square_range hi hxprev
      have hF' := F_upper (M-2) (f (M-2)+x) (by
        have hrec := f_rec (M-3)
        rw [show M-3+2=M-1 by dsimp [M]; omega,show M-3+1=M-2 by dsimp [M]; omega] at hrec
        rw [show M-2+1=M-1 by dsimp [M]; omega]
        omega)
      have hU : U (M-2)=f (i+2) := by
        rw [show M-2=2*(i+1)+1 by dsimp [M]; omega,U_odd]
      rw [hU] at hF'
      rw [hnx,F_split (j:=M) (by dsimp [M]; omega)
        (hx.trans_le (hP.2.le.trans (f_monotone (by dsimp [M]; omega)))),
        H_gap_rec (j:=M) (by dsimp [M]; omega) ((hx.trans hP.2).trans_le hmon)]
      unfold L
      omega
    · have hF := hsquare.2.2 x hx
      have hH := H_le_previous (j:=j) (by dsimp [j]; omega) (by omega : f j≤x)
        (fun m hm => F_upper (j-2) m (by rw [show j-2+1=j-1 by dsimp [j]; omega]; exact hm))
      have hU : U (j-2)=f (i-1) := by
        rw [show j-2=2*(i-2)+1 by dsimp [j]; omega,U_odd,show i-2+1=i-1 by omega]
      rw [hU] at hH
      have h := F_gap_even j 3 x hj (by decide) (by omega : f j≤x)
        (by rw [hji]; exact hx.trans hP.2)
      rw [show j+2*3=M by omega] at h
      rw [hnx,h.1,L,lucas_expand i (by omega)]
      omega


end LucasFarey
