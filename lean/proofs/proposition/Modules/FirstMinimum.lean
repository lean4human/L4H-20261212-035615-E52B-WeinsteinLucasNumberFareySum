import Envelope

namespace LucasFarey

def P (i : ℕ) := f i ^ 2 - 1

theorem P_rec (i : ℕ) (hi : 2≤ i) : P i = f (2*i-1)+P (i-2) := by
  have hf := f_rec (i-2)
  rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at hf
  have hd := Nat.fib_two_mul i
  change Nat.fib (2*i) = Nat.fib i * (2 * f i - Nat.fib i) at hd
  rw [show Nat.fib i=f (i-1) by unfold f; rw [show i-1+1=i by omega],
    show Nat.fib (2*i)=f (2*i-1) by unfold f; rw [show 2*i-1+1=2*i by omega]] at hd
  have hsub : 2*f i-f (i-1) = f i+f (i-2) := by omega
  rw [hsub] at hd
  have hsq : f i ^ 2 = f (2*i-1)+f (i-2)^2 := by nlinarith
  have hpos : 1≤f (i-2)^2 := by have := f_positive (i-2); nlinarith
  unfold P
  omega

theorem P_interval (i : ℕ) (hi : 2≤ i) : f (2*i-1)≤P i ∧ P i<f (2*i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i≤3
    · interval_cases i <;> decide
    · have h := ih (i-2) (by omega) (by omega)
      have hrec := P_rec i hi
      have hm := f_monotone (show 2*(i-2)≤2*i-2 by omega)
      have hfr := f_rec (2*i-2)
      rw [show 2*i-2+2=2*i by omega,show 2*i-2+1=2*i-1 by omega] at hfr
      omega

theorem square_minimum (i : ℕ) (hi : 2≤ i) :
    F (P i)=f i ∧ H (2*i-1) (P i)=f (i-1) ∧ ∀ n<P i, F n<f i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i≤4
    · interval_cases i
      · constructor
        · rw [F_eq_B (k:=3) (by decide : P 2<f (3+1))]
          decide
        · constructor
          · decide
          · intro n hn
            have hF : F n = B 3 n := F_eq_B (by
              have hb : P 2<f (3+1) := by decide
              omega)
            rw [hF]
            change n<3 at hn
            interval_cases n <;> decide
      · constructor
        · rw [F_eq_B (k:=5) (by decide : P 3<f (5+1))]
          decide
        · constructor
          · decide
          · intro n hn
            have hF : F n = B 5 n := F_eq_B (by
              have hb : P 3<f (5+1) := by decide
              omega)
            rw [hF]
            change n<8 at hn
            interval_cases n <;> decide
      · constructor
        · rw [F_eq_B (k:=7) (by decide : P 4<f (7+1))]
          decide
        · constructor
          · decide
          · intro n hn
            have hF : F n = B 7 n := F_eq_B (by
              have hb : P 4<f (7+1) := by decide
              omega)
            rw [hF]
            change n<24 at hn
            interval_cases n <;> decide
    · have hi' : 5≤ i := by omega
      have him := ih (i-2) (by omega) (by omega)
      have hPi := P_rec i hi
      have hp := P_interval (i-2) (by omega)
      let j := 2*i-1
      let k := 2*(i-2)-1
      have hki : k+4=j := by dsimp [k,j]; omega
      have hkp : k+1=2*(i-2) := by dsimp [k]; omega
      have hant := F_gap_even k 2 (P (i-2)) (by dsimp [k]; omega) (by decide)
        hp.1 (by rw [hkp]; exact hp.2)
      have hfr := f_rec (i-2)
      rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at hfr
      have hfr' := f_rec (i-3)
      rw [show i-3+2=i-1 by omega,show i-3+1=i-2 by omega] at hfr'
      have himH := him.2.1
      change H k (P (i-2))=f (i-2-1) at himH
      rw [show i-2-1=i-3 by omega] at himH
      have hres : F (P i)=f i ∧ H j (P i)=f (i-1) := by
        rw [hPi]
        change F (f j+P (i-2))=f i ∧ H j (f j+P (i-2))=f (i-1)
        rw [show k+2*2=j by omega] at hant
        rw [hant.1,hant.2,him.1,himH]
        omega
      refine ⟨hres.1,hres.2,?_⟩
      intro n hn
      by_cases hnprev : n<f j
      · have hu := F_upper (j-1) n (by rwa [show j-1+1=j by dsimp [j]; omega])
        rw [show j-1=2*(i-1) by dsimp [j]; omega,U_even _ (by omega),
          show i-1-1=i-2 by omega] at hu
        have hstrict := f_strict (show 1≤ i-2 by omega) (show i-2< i-1 by omega)
        omega
      · let x := n-f j
        have hnx : n=f j+x := by dsimp [x]; omega
        have hx : x<P (i-2) := by dsimp [j] at hnx; omega
        by_cases hxs : x<f k
        · rw [hnx,F_split (j:=j) (by dsimp [j]; omega) (hx.trans_le
              (hp.2.le.trans (f_monotone (by dsimp [j]; omega)))),
              H_gap_rec (j:=j) (by dsimp [j]; omega)
                (hxs.trans_le (f_monotone (by dsimp [j,k]; omega)))]
          have hF1 := F_upper (k-1) x (by rwa [show k-1+1=k by dsimp [k]; omega])
          rw [show k-1=2*(i-3) by dsimp [k]; omega,U_even _ (by omega),
            show i-3-1=i-4 by omega] at hF1
          have hfrj := f_rec (j-3)
          rw [show j-3+2=j-1 by dsimp [j]; omega,show j-3+1=j-2 by dsimp [j]; omega] at hfrj
          have hF2 := F_upper (j-2) (f (j-2)+x) (by
            rw [show j-2+1=j-1 by omega]
            have hmon := f_monotone (show k≤j-3 by omega)
            omega)
          have hU : U (j-2) = f (i-1) := by
            rw [show j-2=2*(i-2)+1 by dsimp [j]; omega,U_odd,show i-2+1=i-1 by omega]
          rw [hU] at hF2
          have hstrict := f_strict (show 1≤ i-4 by omega) (show i-4< i-3 by omega)
          have hfr'' := f_rec (i-4)
          rw [show i-4+2=i-2 by omega,show i-4+1=i-3 by omega] at hfr''
          omega
        · have hg := F_gap_even k 2 x (by dsimp [k]; omega) (by decide)
              (by omega : f k≤x) (by rw [hkp]; exact hx.trans hp.2)
          rw [show k+2*2=j by omega] at hg
          have hh := H_le_previous (j:=k) (by dsimp [k]; omega) (by omega : f k≤x)
            (fun m hm => F_upper (k-2) m (by rw [show k-2+1=k-1 by dsimp [k]; omega];exact hm))
          rw [show k-2=2*(i-4)+1 by dsimp [k]; omega,U_odd,
            show i-4+1=i-3 by omega] at hh
          rw [hnx,hg.1]
          have hlt := him.2.2 x hx
          omega


end LucasFarey
