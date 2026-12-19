import Mathlib

namespace LucasFarey

def mobiusColumn (a : ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.2, (a : ℤ)*p.2-p.1)

def continuedColumn (A : List ℕ) (p : ℤ × ℤ) : ℤ × ℤ :=
  A.foldr mobiusColumn p

def columnValue (p : ℤ × ℤ) : ℚ := (p.1 : ℚ)/(p.2 : ℚ)

def mobiusValue (a : ℕ) (x : ℚ) : ℚ := 1/((a : ℚ)-x)

def continuedValue (A : List ℕ) (x : ℚ) : ℚ :=
  A.foldr mobiusValue x

def fareySum (x y : ℚ) : ℚ := ((x.num+y.num : ℤ) : ℚ)/((x.den+y.den : ℕ) : ℚ)

def admissible (p : ℤ × ℤ) : Prop := 0 ≤ p.1 ∧ p.1 < p.2 ∧ IsCoprime p.1 p.2

theorem mobius_admissible (a : ℕ) (p : ℤ × ℤ)
    (ha : 2 ≤ a) (hp : admissible p) : admissible (mobiusColumn a p) := by
  obtain ⟨h1,h2,h3⟩ := hp
  have ha' : (2:ℤ) ≤ a := by exact_mod_cast ha
  have hq : 0 < p.2 := by omega
  have hmul := mul_le_mul_of_nonneg_right ha' hq.le
  refine ⟨hq.le, ?_, ?_⟩
  · change p.2 < (a:ℤ)*p.2-p.1
    omega
  · obtain ⟨u,v,h⟩ := h3
    refine ⟨u*(a:ℤ)+v,-u,?_⟩
    dsimp [mobiusColumn]
    linear_combination h

theorem continued_admissible (A : List ℕ) (p : ℤ × ℤ)
    (ha : ∀ a ∈ A, 2 ≤ a) (hp : admissible p) :
    admissible (continuedColumn A p) := by
  induction A with
  | nil => exact hp
  | cons a A ih =>
    apply mobius_admissible
    · exact ha a (by simp)
    · exact ih (fun a h => ha a (List.mem_cons_of_mem _ h))

theorem columnValue_mobius (a : ℕ) (p : ℤ × ℤ) (ha : 2 ≤ a) (hp : admissible p) :
    columnValue (mobiusColumn a p) = mobiusValue a (columnValue p) := by
  have hq : (p.2:ℚ) ≠ 0 := by
    exact_mod_cast (show p.2 ≠ 0 by obtain ⟨h1,h2,_⟩ := hp; omega)
  have hnew := (mobius_admissible a p ha hp).2.1
  have hnew' : ((a:ℚ)*(p.2:ℚ)-(p.1:ℚ)) ≠ 0 := by
    exact_mod_cast (show (a:ℤ)*p.2-p.1 ≠ 0 by
      change p.2 < (a:ℤ)*p.2-p.1 at hnew
      obtain ⟨h1,h2,_⟩ := hp
      omega)
  have htail : (a:ℚ)-(p.1:ℚ)/(p.2:ℚ) ≠ 0 := by
    intro h
    apply hnew'
    field_simp [hq] at h
    linarith
  simp only [columnValue,mobiusColumn,mobiusValue,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  field_simp [hq,hnew',htail]

theorem columnValue_continued (A : List ℕ) (p : ℤ × ℤ)
    (ha : ∀ a ∈ A, 2 ≤ a) (hp : admissible p) :
    columnValue (continuedColumn A p) = continuedValue A (columnValue p) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have ha' : ∀ a ∈ A, 2 ≤ a := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    change columnValue (mobiusColumn a (continuedColumn A p)) =
      mobiusValue a (continuedValue A (columnValue p))
    rw [columnValue_mobius a _ (ha a (by simp)) (continued_admissible A p ha' hp),ih ha']

theorem continued_add (A : List ℕ) (p q : ℤ × ℤ) :
    continuedColumn A (p+q) = continuedColumn A p + continuedColumn A q := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change mobiusColumn a (continuedColumn A (p+q)) =
      mobiusColumn a (continuedColumn A p)+mobiusColumn a (continuedColumn A q)
    rw [ih]
    apply Prod.ext <;> simp [mobiusColumn]
    ring

theorem columnValue_num_den (p : ℤ × ℤ) (hp : admissible p) :
    (columnValue p).num = p.1 ∧ ((columnValue p).den : ℤ) = p.2 := by
  obtain ⟨h1,h2,hc⟩ := hp
  have hq : 0 < p.2 := by omega
  have hg := Int.isCoprime_iff_nat_coprime.mp hc
  exact ⟨Rat.num_div_eq_of_coprime hq hg,Rat.den_div_eq_of_coprime hq hg⟩

theorem columnValue_add (p q : ℤ × ℤ) (hp : admissible p) (hq : admissible q) :
    columnValue (p+q) = fareySum (columnValue p) (columnValue q) := by
  obtain ⟨hp1,hp2⟩ := columnValue_num_den p hp
  obtain ⟨hq1,hq2⟩ := columnValue_num_den q hq
  unfold fareySum
  rw [hp1,hq1]
  change ((p.1+q.1:ℤ):ℚ)/((p.2+q.2:ℤ):ℚ) =
    ((p.1+q.1:ℤ):ℚ)/(((columnValue p).den+(columnValue q).den:ℕ):ℚ)
  rw [Nat.cast_add, ← Int.cast_natCast (R := ℚ) (columnValue p).den,
    ← Int.cast_natCast (R := ℚ) (columnValue q).den, hp2,hq2]
  simp only [Int.cast_add]

theorem continued_mediant (A : List ℕ) (ha : ∀ a ∈ A, 2 ≤ a) :
    continuedValue (A ++ [4]) 0 =
      fareySum (continuedValue A 0) (continuedValue (A ++ [3]) 0) := by
  have hp : admissible ((0,1):ℤ×ℤ) := ⟨by decide,by decide,⟨0,1,by decide⟩⟩
  have hq : admissible ((1,3):ℤ×ℤ) := ⟨by decide,by decide,⟨1,0,by decide⟩⟩
  have hsum : admissible ((1,4):ℤ×ℤ) := ⟨by decide,by decide,⟨1,0,by decide⟩⟩
  have h := columnValue_add _ _ (continued_admissible A _ ha hp) (continued_admissible A _ ha hq)
  rw [← continued_add] at h
  change columnValue (continuedColumn A (1,4)) =
    fareySum (columnValue (continuedColumn A (0,1))) (columnValue (continuedColumn A (1,3))) at h
  rw [columnValue_continued A _ ha hsum,columnValue_continued A _ ha hp,columnValue_continued A _ ha hq] at h
  norm_num [columnValue] at h
  simp only [continuedValue, List.foldr_append, List.foldr_cons, List.foldr_nil, mobiusValue]
  norm_num
  exact h


end LucasFarey
